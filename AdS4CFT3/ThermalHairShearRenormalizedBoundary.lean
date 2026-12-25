import AdS4CFT3.ThermalHairShearTransferSystem

/-!
# Actual finite gauge-invariant shear readout at the conformal boundary

Although Ψ can grow linearly, the electric source E and the
subtracted momentum Ψ−fE both have finite limits. This is proved from
the bulk master equation, with no boundedness or asymptotic series
assumed for the unknown field. The subtraction height is geometrically
normalized, and a constant shift changes only a finite source contact.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter MeasureTheory
open scoped Topology
variable {R q : ℝ} {D S : ℝ→ℝ} {ψ : ℝ→ℂ} {z : ℂ}

lemma radial_integrable_tail {a : ℝ} {A : ℝ→ℂ} {v : ℂ}
    (C : ContinuousOn A (Ioi a)) (T : Tendsto (fun r:ℝ=>A r*(r:ℂ)^2) atTop (𝓝 v)) :
    ∃ d : ℝ,a<d ∧ IntegrableOn A (Ioi d) := by
  let K:=‖v‖+1
  obtain ⟨d,D⟩:=eventually_atTop.mp ((eventually_gt_atTop (max a 0)).and (T.norm.eventually (Iio_mem_nhds (lt_add_one _))))
  have p:=D d le_rfl
  have e:a<d:=(le_max_left a 0).trans_lt p.1
  have u:0<d:=(le_max_right a 0).trans_lt p.1
  refine ⟨d,e,?_⟩
  apply Jost.integrable_scaled (P:=fun x=>x^2) (K:=K) (C.mono (Ioi_subset_Ioi e.le))
    (fun x h=>sq_pos_of_pos (u.trans h)) ((norm_nonneg v).trans (lt_add_one _).le)
  · apply (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) u).congr_fun _ measurableSet_Ioi
    intro x h; dsimp only; rw [show (-2:ℝ)= -(2:ℕ) by norm_num,Real.rpow_neg (u.trans h).le,Real.rpow_natCast]
  · intro x h; simpa only [Complex.ofReal_pow] using (D x h.le).2.le

theorem AdSEnd.transfer (G : AdSEnd R D S) (H : Master R q z D S ψ) :
    ∃ d : ℝ,R<d ∧ Jost.Transfer d (alphaUV R S) (betaUV R q z D S) (Y R S ψ) (J R S ψ) := by
  obtain ⟨_,hTop⟩:=height_boundary G.radius G.speed G.positive G.unit
  obtain ⟨b,bd⟩:=eventually_atTop.mp ((eventually_gt_atTop R).and (hTop.eventually (eventually_gt_atTop 0)))
  have rb:= (bd b le_rfl).1
  have hp (x : ℝ) (e : b<x) : 0<height R S x:=(bd x e.le).2
  have sub:Ioi b⊆Ioi R:=Ioi_subset_Ioi rb.le
  have c:ContinuousOn (height R S) (Ioi b):=fun x e=>(height_jet G.radius G.speed G.positive (rb.trans e)).continuousAt.continuousWithinAt
  have p:ContinuousOn (shearP S) (Ioi b):=(shearP_cont G.radius G.speed).mono sub
  have A:ContinuousOn (alphaUV R S) (Ioi b):=((Complex.continuous_ofReal.comp_continuousOn p).mul
    ((Complex.continuous_ofReal.comp_continuousOn c).pow 2)).inv₀ (fun x e=>mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (shearP_pos G.radius G.positive (rb.trans e)).ne') (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hp x e).ne')))
  have tw:ContinuousOn (timeWeight S) (Ioi b):=((G.speed.mono sub).mul (continuousOn_id.pow 2)).inv₀
    (fun x e=>mul_ne_zero (G.positive x (rb.trans e)).ne' (pow_ne_zero 2 (G.radius.trans (rb.trans e)).ne'))
  have W:ContinuousOn (waveLoad D S q z) (Ioi b):=(((Complex.continuous_ofReal.comp_continuousOn (G.lapse.mono sub)).const_mul
    ((q:ℂ)^2)).div (Complex.continuous_ofReal.continuousOn.pow 4)
    (fun x e=>pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (G.radius.trans (rb.trans e)).ne'))).add
    ((Complex.continuous_ofReal.comp_continuousOn tw).const_mul (z^2))
  have B:ContinuousOn (betaUV R q z D S) (Ioi b):=W.mul ((Complex.continuous_ofReal.comp_continuousOn c).pow 2)
  obtain ⟨u,v⟩:=G.transfer_asymptotics q z
  obtain ⟨x,xb,X⟩:=radial_integrable_tail A u
  obtain ⟨y,yb,Yi⟩:=radial_integrable_tail B v
  let d:=max x y
  have bd':b<d:=xb.trans_le (le_max_left ..)
  have ON (x : ℝ) (h : d<x) : height R S x≠0:=(hp x (bd'.trans h)).ne'
  exact ⟨d,rb.trans bd',fun x e=>H.Y_jet G (rb.trans (bd'.trans e)) (ON x e),
    fun x e=>H.J_jet G (rb.trans (bd'.trans e)) (ON x e),A.mono (Ioi_subset_Ioi bd'.le),
    B.mono (Ioi_subset_Ioi bd'.le),X.mono_set (Ioi_subset_Ioi (le_max_left ..)),Yi.mono_set (Ioi_subset_Ioi (le_max_right ..))⟩

def boundarySource (R : ℝ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) := limUnder atTop (Y R S ψ)
def boundaryMomentum (R : ℝ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) := -limUnder atTop (J R S ψ)

theorem Master.boundary_readout (H : Master R q z D S ψ) (G : AdSEnd R D S) :
    Tendsto (flux S ψ) atTop (𝓝 (boundarySource R S ψ)) ∧
    Tendsto (fun r=>ψ r-(height R S r:ℂ)*flux S ψ r) atTop (𝓝 (boundaryMomentum R S ψ)) := by
  obtain ⟨_,_,T⟩:=G.transfer H
  obtain ⟨v,j⟩:=T.limits
  obtain ⟨_,ht⟩:=height_boundary G.radius G.speed G.positive G.unit
  have n:Tendsto (fun r=>(height R S r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp ht)
  constructor
  · have k:=v.add (j.mul n); simp only [mul_zero,add_zero] at k; apply k.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with r p
    unfold Y J; field_simp [Complex.ofReal_ne_zero.mpr (show 0<height R S r from p).ne'] <;> ring
  · apply j.neg.congr'; filter_upwards with r; unfold J; ring

lemma Master.contact_shift (H : Master R q z D S ψ) (G : AdSEnd R D S) (c : ℝ) :
    Tendsto (fun r=>ψ r-((height R S r+c:ℝ):ℂ)*flux S ψ r) atTop
      (𝓝 (boundaryMomentum R S ψ-(c:ℂ)*boundarySource R S ψ)) := by
  obtain ⟨s,p⟩:=H.boundary_readout G
  apply (p.sub (s.const_mul (c:ℂ))).congr'; filter_upwards with r; push_cast; ring

#print axioms Master.boundary_readout
#print axioms Master.contact_shift
end AdS4CFT3.Scalar.Thermal.Shear
