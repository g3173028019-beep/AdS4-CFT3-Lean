import AdS4CFT3.ThermalHairJostFieldEquation
import AdS4CFT3.ThermalHairJostOscillatoryTip

/-!
# First *regular* normal derivative of the constructed complex infalling mode

The incoming solution was obtained in C⁰ with no horizon slope prescribed.
We recover that slope, including on the imaginary axis where the bare
optical phase oscillates indefinitely. Subtract the current of a linear
comparison field before estimating its modulus. No analyticity of the
background, Frobenius series, or complex l'Hôpital theorem is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R b c M k U0 : ℝ} {S U τ : ℝ→ℝ} {h : ℝ→ℂ} {z a : ℂ}

def indicial (R k U0 : ℝ) (z a : ℂ) := ((U0:ℂ)-2*z*(R:ℂ))*a/((R:ℂ)^2*((k:ℂ)+2*z))
def compareCoeff (R : ℝ) (z : ℂ) (S : ℝ→ℝ) (x : ℝ) := 1+2*z*((x-R:ℝ):ℂ)/(S x:ℂ)

lemma tip_denominator (k0 : 0<k) (Z : 0≤z.re) : (k:ℂ)+2*z≠0 := by
  intro e; have g:=congrArg Complex.re e; simp [Complex.add_re,Complex.mul_re] at g; linarith

lemma compare_limit (G : Background R k U0 S U τ) :
    Tendsto (compareCoeff R z S) (𝓝[>]R) (𝓝 (1+2*z/(k:ℂ))) := by
  have e:=(Complex.continuous_ofReal.continuousAt.tendsto.comp (G.normal.inv₀ G.nonextreme.ne')).const_mul (2*z)
  rw [div_eq_mul_inv,←Complex.ofReal_inv]
  apply (e.const_add 1).congr'
  filter_upwards with x
  change 1+2*z*(((S x/(x-R))⁻¹:ℝ):ℂ)=1+2*z*((x-R:ℝ):ℂ)/(S x:ℂ)
  rw [inv_div,Complex.ofReal_div]; ring

lemma comparison_jet (G : Background R k U0 S U τ) {x : ℝ} (rx : R<x) :
    HasDerivAt (fun y=>phase z τ y*((y-R:ℝ):ℂ)) (phase z τ x*compareCoeff R z S x) x := by
  apply ((G.phase_jet rx).fun_mul (((hasDerivAt_id x).sub_const R).ofReal_comp)).congr_deriv
  simp only [compareCoeff,id_eq,Complex.ofReal_one]; ring

theorem ExteriorSeed.regular_derivative (G : Background R k U0 S U τ) (Z : 0≤z.re)
    (H : ExteriorSeed R (phase z τ) (load z U) (principal S) a h) :
    Tendsto (deriv h) (𝓝[>]R) (𝓝 (indicial R k U0 z a)) := by
  let b:=R+1
  have rb:R<b:=lt_add_one _
  obtain ⟨c,M,A⟩:=G.admissible Z b rb
  let w:=phase z τ
  let V:=load z U
  let p:=principal S
  let l0:=((U0:ℂ)-2*z*(R:ℂ))*a
  let d0:=1+2*z/(k:ℂ)
  have kn: (k:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.nonextreme.ne'
  have rn: (R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.radius.ne'
  have dn:d0≠0:=by
    intro n; have j:=tip_denominator G.nonextreme Z
    dsimp [d0] at n; field_simp [kn] at n; apply j; linear_combination n
  let α:=l0/d0
  let K:=inner R b w V h
  let E (x : ℝ):=V x*h x-compareCoeff R z S x*α
  let F (x : ℝ):=K x-(w x*((x-R:ℝ):ℂ))*α
  have t:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have zero:Tendsto E (𝓝[>]R) (𝓝 0):=by
    have u:=Complex.continuous_ofReal.continuousAt.tendsto.comp G.tip
    have v:=(Complex.continuous_ofReal.continuousAt.tendsto.comp t).const_mul (2*z)
    have h0:Tendsto h (𝓝[>]R) (𝓝 a):=H.horizon ▸ H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have j:=((u.sub v).mul h0).sub ((compare_limit (z:=z) G).mul_const α)
    change Tendsto E _ (𝓝 (l0-d0*α)) at j
    have q:l0-d0*α=0:=by dsimp only [α]; field_simp [dn] <;> ring
    rwa [q] at j
  have K0:Tendsto K (𝓝[>]R) (𝓝 0):=by
    have J:K R=0:=by simp [K,inner]
    exact J ▸ (A.inner_continuous H.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have f0:Tendsto F (𝓝[>]R) (𝓝 0):=by
    simpa only [zero_mul,sub_zero] using K0.sub ((vanishing_weighted_radius rb A.order).mul_const α)
  have d (x : ℝ) (i : x∈Ioo R b) : HasDerivAt F (w x*E x) x := by
    apply ((A.inner_jet H.continuous i).fun_sub ((comparison_jet (z:=z) G i.1).mul_const α)).congr_deriv
    unfold E w V; ring
  have ratio:=oscillatory_remainder_limit rb A.order A.nonzero d f0 zero
  have pre:Tendsto (fun x=>K x/(w x*((x-R:ℝ):ℂ))) (𝓝[>]R) (𝓝 α):=by
    have j:=ratio.add_const α; rw [zero_add] at j; apply j.congr'
    filter_upwards [Ioo_mem_nhdsGT rb] with x i
    have n:w x≠0:=A.nonzero x ⟨i.1,i.2.le⟩
    have ur:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr i.1).ne'
    change (K x-(w x*((x-R:ℝ):ℂ))*α)/(w x*((x-R:ℝ):ℂ))+α=_
    field_simp [n,ur] <;> ring
  have slope:=pre.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (G.principal_normal.inv₀ (mul_pos (sq_pos_of_pos G.radius) G.nonextreme).ne'))
  have ev:(α*((R^2*k)⁻¹:ℝ):ℂ)=indicial R k U0 z a:=by
    unfold α l0 d0 indicial; push_cast
    field_simp [kn,rn,tip_denominator G.nonextreme Z] <;> ring
  rw [ev] at slope
  apply slope.congr'
  filter_upwards [Ioo_mem_nhdsGT rb] with x i
  rw [((H.slab b rb).field_jet A i).deriv]
  have n:w x≠0:=A.nonzero x ⟨i.1,i.2.le⟩
  have pn:(p x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (A.positive (show x∈Ioc R b from ⟨i.1,i.2.le⟩)).ne'
  have ur:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr i.1).ne'
  change K x/(w x*((x-R:ℝ):ℂ))*(((p x/(x-R))⁻¹:ℝ):ℂ)=K x/(w x*(p x:ℂ))
  simp only [Complex.ofReal_inv,Complex.ofReal_div]; field_simp [n,pn,ur] <;> ring

#print axioms ExteriorSeed.regular_derivative
end AdS4CFT3.Scalar.Thermal.Jost
