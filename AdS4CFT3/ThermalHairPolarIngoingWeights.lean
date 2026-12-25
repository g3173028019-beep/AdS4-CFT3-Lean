import AdS4CFT3.ThermalHairPolarIngoingInverse
import AdS4CFT3.ThermalHairPolarPositiveRedshift

/-!
# Physical integrating factors for the two distinct advanced transport rows

For scalar slope use w=exp(2zτ) and p=r²S; for the shift use w=exp(2zτ)DS
and p=S. The latter modulus is outward-monotone even at imaginary z because
(DS)′=DZ>0 on the *actual* small-hair exterior. Its horizon load is
2(k+z), not k+2z. Treating both weights as a scalar probe would miss this.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Jost Set Filter
open scoped Topology

def scalarLoad (S : ℝ→ℝ) (z : ℂ) (r : ℝ) := 2*(r:ℂ)*(S r:ℂ)+(r:ℂ)^2*((deriv S r:ℝ):ℂ)+2*z*(r:ℂ)^2
def shiftWeight (D S τ : ℝ→ℝ) (z : ℂ) (r : ℝ) := Jost.phase z τ r*(D r:ℂ)*(S r:ℂ)
def shiftLoad (D S : ℝ→ℝ) (z : ℂ) (r : ℝ) := 2*((deriv S r:ℝ):ℂ)+(S r:ℂ)*((deriv D r:ℝ):ℂ)/(D r:ℂ)+2*z

lemma one_slab {R b c : ℝ} {p : ℝ→ℝ} {w : ℝ→ℂ}
    (rb : R<b) (cp : 0<c) (wc : ContinuousOn w (Ioc R b)) (pc : ContinuousOn p (Ioc R b))
    (wn : ∀ t∈Ioc R b,w t≠0) (m : MonotoneOn (fun t=>‖w t‖) (Ioc R b))
    (B : ∀ x∈Ioc R b,c*(x-R)≤p x) : Patch R b c 1 w (fun _=>1) p :=
  ⟨rb,cp,by norm_num,wc,continuousOn_const,pc,wn,m,fun _ _=>by simp,B⟩

theorem optical_scalar_inverse {R b k d : ℝ} {D S τ : ℝ→ℝ} (G : Shear.ArealData R k d D S τ)
    (rb : R<b) {z : ℂ} (hz : 0≤z.re) :
    ∃ l,InverseData R b l (R^2*k) (Jost.phase z τ) (principal S) (scalarLoad S z) ((R:ℂ)^2*((k:ℂ)+2*z)) := by
  obtain ⟨l,lp,lb⟩:=G.optical.slab_principal rb
  have m:Ioc R b⊆Ioi R:=fun _ h=>h.1
  have w:ContinuousOn (Jost.phase z τ) (Ioi R):=fun r e=>(G.optical.phase_jet (z:=z) e).continuousAt.continuousWithinAt
  have sp:ContinuousOn (principal S) (Ioi R):=(continuousOn_id.pow 2).mul G.optical.speed
  refine ⟨l,one_slab rb lp (w.mono m) (sp.mono m) (fun x _=>Complex.exp_ne_zero _) ((G.optical.phase_order hz).mono m) lb,
    mul_pos (sq_pos_of_pos G.optical.radius) G.optical.nonextreme,G.optical.principal_normal,?_,?_,?_⟩
  · intro r e
    apply ((G.optical.phase_jet (z:=z) e.1).fun_mul (principal_product (G.radial r e.1)).ofReal_comp).congr_deriv
    unfold scalarLoad Jost.principal;push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (G.optical.positive r e.1).ne'];ring
  · have i:Tendsto (fun x : ℝ=>(x:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have s:Tendsto (fun x=>(S x:ℂ)) (𝓝[>]R) (𝓝 0):=by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp G.tip_zero
    have ss:=(Complex.continuous_ofReal.tendsto k).comp G.radialTip
    have L:=(((i.const_mul 2).mul s).add ((i.pow 2).mul ss)).add ((i.pow 2).const_mul (2*z))
    have eq:(2*(R:ℂ)*0+(R:ℂ)^2*(k:ℂ))+(2*z)*(R:ℂ)^2=(R:ℂ)^2*((k:ℂ)+2*z):=by ring
    rw [←eq];exact L
  · apply mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr G.optical.radius.ne'))
    intro eq;have t:=congrArg Complex.re eq;simp [Complex.add_re,Complex.mul_re] at t
    linarith [G.optical.nonextreme]

theorem density_outward {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ t,R<t → 0<qOrbitSlope D S t) : StrictMonoOn (fun t=>D t*S t) (Ioi R) := by
  have j (t : ℝ) (e : R<t) : HasDerivAt (fun t=>D t*S t) (D t*qOrbitSlope D S t) t:=by
    apply ((A.lapseSmooth t e).hasDerivAt.fun_mul (A.speedSmooth t e).hasDerivAt).congr_deriv
    unfold qOrbitSlope;field_simp [(A.lapse t e).ne'];ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi R) (fun t e=>(j t e).continuousAt.continuousWithinAt)
  intro t e
  have p:=interior_subset e
  rw [(j t p).deriv];exact mul_pos (A.lapse t p) (Z t p)

theorem optical_shift_inverse {g γ R b k d p : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (Z : ∀ t,R<t → 0<qOrbitSlope D S t) (rb : R<b) {z : ℂ} (hz : 0≤z.re) :
    ∃ l,InverseData R b l k (shiftWeight D S τ z) S (shiftLoad D S z) (2*((k:ℂ)+z)) := by
  obtain ⟨c,cp,cb⟩:=G.optical.slab_principal rb
  have bp:=G.optical.radius.trans rb
  have ds:ContinuousOn D (Ioi R):=fun t e=>(A.lapseSmooth t e).continuousAt.continuousWithinAt
  have wh:ContinuousOn (Jost.phase z τ) (Ioi R):=fun t e=>(G.optical.phase_jet (z:=z) e).continuousAt.continuousWithinAt
  have wc:ContinuousOn (shiftWeight D S τ z) (Ioi R):= (wh.mul (Complex.continuous_ofReal.comp_continuousOn ds)).mul
    (Complex.continuous_ofReal.comp_continuousOn G.optical.speed)
  have norm t (e : R<t) : ‖shiftWeight D S τ z t‖=‖Jost.phase z τ t‖*(D t*S t):=by
    simp [shiftWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (A.lapse t e),abs_of_pos (A.speed t e),mul_assoc]
  have sub:Ioc R b⊆Ioi R:=fun t e=>e.1
  have W:MonotoneOn (fun t=>‖shiftWeight D S τ z t‖) (Ioc R b):=by
    intro x ex y ey xy;dsimp only;rw [norm x ex.1,norm y ey.1]
    exact mul_le_mul (G.optical.phase_order hz ex.1 ey.1 xy) ((density_outward A Z).monotoneOn ex.1 ey.1 xy)
      (mul_nonneg (A.lapse x ex.1).le (A.speed x ex.1).le) (norm_nonneg _)
  refine ⟨c/b^2,one_slab rb (div_pos cp (sq_pos_of_pos bp)) (wc.mono sub) (G.optical.speed.mono sub)
    (fun x e=>by simp [shiftWeight,Jost.phase,(A.lapse x e.1).ne',(A.speed x e.1).ne']) W ?_,
    G.optical.nonextreme,G.optical.normal,?_,?_,?_⟩
  · intro t e
    have h:=cb t e;unfold Jost.principal at h
    have sq:t^2≤b^2:=by nlinarith [e.2,G.optical.radius.trans e.1,sq_nonneg (b-t)]
    calc c/b^2*(t-R) = (c*(t-R))/b^2 := by ring
         _ ≤ S t := (div_le_iff₀ (sq_pos_of_pos bp)).mpr (h.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right sq (A.speed t e.1).le))
  · intro t e
    have w:=G.optical.phase_jet (z:=z) e.1
    have d:=(A.lapseSmooth t e.1).hasDerivAt.ofReal_comp
    have s:=(A.speedSmooth t e.1).hasDerivAt.ofReal_comp
    apply (((w.fun_mul d).fun_mul s).fun_mul s).congr_deriv
    unfold shiftLoad shiftWeight
    field_simp [Complex.ofReal_ne_zero.mpr (A.lapse t e.1).ne',Complex.ofReal_ne_zero.mpr (A.speed t e.1).ne'];ring
  · have d':=(Complex.continuous_ofReal.tendsto _).comp (lapse_tip A G.optical.tip ph)
    have d0:=(Complex.continuous_ofReal.tendsto _).comp G.optical.tip
    have sr:=(Complex.continuous_ofReal.tendsto k).comp G.radialTip
    have s0:Tendsto (fun x=>(S x:ℂ)) (𝓝[>]R) (𝓝 0):=by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp G.tip_zero
    have L:=(sr.const_mul 2).add ((s0.mul d').div d0 (Complex.ofReal_ne_zero.mpr dp.ne')) |>.add_const (2*z)
    have eq:2*(k:ℂ)+(0:ℂ)*((d*(γ*R*p^2):ℝ):ℂ)/(d:ℂ)+2*z=2*((k:ℂ)+z):=by ring
    rw [←eq];exact L
  · apply mul_ne_zero (by norm_num);intro eq;have h:=congrArg Complex.re eq
    simp [Complex.add_re] at h;linarith [G.optical.nonextreme]

#print axioms optical_shift_inverse
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
