import AdS4CFT3.ThermalHairOrderedResponsePole

/-!
# The varying-temperature bald static zero mode in physical radius

Reuse C42's nonunit Schwarzschild BF solution, in its original z=R/r
coordinate. The physical radial momentum is exactly −2R³ times the
compact momentum. This establishes the self-adjoint Jacobi equation
on every r>R rather than postulating a radius-dependent boundary
slope as a surrogate for a bulk field.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qSchwF (R r : ℝ) := qBlack r (qVacMass R)

def qSchwZ (R r : ℝ) := R/r

def qSchwMode (R r : ℝ) := qRadiusField (qShapeShift R) (qSchwZ R r)

def qSchwPotential (r : ℝ) := -(9/4)*r^2

lemma qSchwZ_jet {R r : ℝ} (n : r≠0) : HasDerivAt (qSchwZ R) (-R/r^2) r := by
  apply ((hasDerivAt_const r R).fun_div (hasDerivAt_id' r) n).congr_deriv; simp

lemma qSchwZ_mem {R r : ℝ} (A : 0<R) (p : R<r) : qSchwZ R r ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos A (A.trans p),(div_lt_one (A.trans p)).mpr p⟩

lemma qSchwZ_horizon {R : ℝ} (A : 0<R) : Tendsto (qSchwZ R) (𝓝[>]R) (𝓝[<]1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have H := (qSchwZ_jet (R:=R) A.ne').continuousAt.tendsto
    rw [show qSchwZ R R=1 by simp [qSchwZ,A.ne']] at H
    exact H.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r p using (qSchwZ_mem A p).2

lemma qSchwZ_uv {R : ℝ} (A : 0<R) : Tendsto (qSchwZ R) atTop (𝓝[>](0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · change Tendsto (fun r : ℝ => R/r) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul R
  · filter_upwards [eventually_gt_atTop R] with r p using (qSchwZ_mem A p).1

lemma qSchwMode_zjet {t z : ℝ} (T : qRadiusSmall t) (p : z∈Ioc (0:ℝ) 1) :
    HasDerivAt (qRadiusField t)
      (2*z*deriv qStatic (z^2)*qRadiusRel t z+qRadiusBase z*(-t*qWS (qRadiusWeight t) (qRadiusLoad t) z)) z := by
  apply ((qRadiusBase_jet p.1).fun_mul (qRadiusRel_jet T p)).congr_deriv; ring

lemma qSchwP_factor {R r : ℝ} (A : 0<R) (p : R<r) :
    qSchwF R r=2*R^2*qRadiusP (qShapeShift R) (qSchwZ R r) := by
  let z := qSchwZ R r
  have Z : 0<z := (qSchwZ_mem A p).1
  have H := qSchwarzschild_weight A (sq_pos_of_pos Z)
  have V : R/z=r := by unfold z qSchwZ; field_simp [A.ne',(A.trans p).ne']
  rw [Real.sqrt_sq Z.le,V] at H
  unfold qSchwF qRadiusP
  change qBlack r (qVacMass R)=2*R^2*((qP (z^2)+qShapeShift R*qShapeWeight (z^2))/(2*z))
  rw [←H]; field_simp [A.ne',Z.ne']

lemma qSchwQ_factor {R r : ℝ} (A : 0<R) (p : R<r) :
    2*R^4/r^2*qRadiusQ (qSchwZ R r)=(9/4)*r^2 := by
  let z := qSchwZ R r
  have Z : 0<z := (qSchwZ_mem A p).1
  have H : (z^2)^(-(5/2):ℝ)=(z^5)⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _),←Real.rpow_natCast_mul Z.le]
    norm_num
  change 2*R^4/r^2*(2*z*(9/16)*(z^2)^(-(5/2):ℝ))=_
  rw [H]; unfold z qSchwZ; field_simp [A.ne',(A.trans p).ne'] <;> ring

lemma qSchwMode_momentum {R r : ℝ} (A : 0<R) (p : R<r) (T : qRadiusSmall (qShapeShift R)) :
    qBFRadialMomentum (fun _ => 1) (qSchwF R) (qSchwMode R) r=
      (-2*R^3)*(qRadiusP (qShapeShift R) (qSchwZ R r)*deriv (qRadiusField (qShapeShift R)) (qSchwZ R r)) := by
  have J := ((qSchwMode_zjet T (Ioo_subset_Ioc_self (qSchwZ_mem A p))).differentiableAt.hasDerivAt.comp r
    (qSchwZ_jet (R:=R) (A.trans p).ne'))
  unfold qBFRadialMomentum; rw [qSchwP_factor A p]
  change 1*r^2*(2*R^2*qRadiusP _ _)*deriv (qRadiusField (qShapeShift R) ∘ qSchwZ R) r=_
  rw [J.deriv]; field_simp [(A.trans p).ne']

/-- Original nonunit vacuum mode in the normalization of the physical
areal Sturm equation (r²Fv′)′=−9r²v/4. -/
theorem qSchwMode_master {R : ℝ} (A : 0<R) (T : qRadiusSmall (qShapeShift R)) :
    QBFLoadedMode R (fun _ => 1) (qSchwF R) (fun r => qSchwPotential r*qSchwMode R r) (qSchwMode R) := by
  constructor
  · intro r p
    exact ((qSchwMode_zjet T (Ioo_subset_Ioc_self (qSchwZ_mem A p))).comp r (qSchwZ_jet (A.trans p).ne')).differentiableAt
  · intro r p
    have K := ((radius_field_geometric_KG T (qSchwZ_mem A p)).comp r (qSchwZ_jet (R:=R) (A.trans p).ne')).const_mul (-2*R^3)
    have E : qBFRadialMomentum (fun _ => 1) (qSchwF R) (qSchwMode R)=ᶠ[𝓝 r]
        (fun x => (-2*R^3)*(qRadiusP (qShapeShift R) (qSchwZ R x)*deriv (qRadiusField (qShapeShift R)) (qSchwZ R x))) := by
      filter_upwards [Ioi_mem_nhds p] with x h using qSchwMode_momentum A h T
    apply (K.congr_of_eventuallyEq E).congr_deriv
    unfold qSchwPotential qSchwMode
    linear_combination (norm:=ring_nf) -(qRadiusField (qShapeShift R) (qSchwZ R r))*(qSchwQ_factor A p)

/-- The perturbative norm estimate is a relative estimate on the
compact interval. It controls positivity at every r, not only fixed r. -/
lemma qSchwMode_positive {R : ℝ} (A : 0<R) (T : qRadiusSmall (qShapeShift R))
    (N : 2*|qShapeShift R| *qRadiusCap<1) {r : ℝ} (p : R≤r) : 0<qSchwMode R r := by
  let z := qSchwZ R r
  have V : 0<z := div_pos A (A.trans_le p)
  have Z : z∈Icc (0:ℝ) 1 := ⟨V.le,(div_le_one (A.trans_le p)).mpr p⟩
  have H := ((qRadiusState (qShapeShift R)-1).norm_coe_le_norm ⟨qClamp z,qClamp_mem z⟩).trans_lt ((qRadius_near T).trans_lt N)
  change 0<qStatic (z^2)*qRadiusRel (qShapeShift R) z
  rw [qRadiusRel_state T Z]
  apply mul_pos (qStatic_pos (sq_pos_of_pos V))
  have K : |qEvaluate (qRadiusState (qShapeShift R)) z-1|<1 := H
  linarith [(abs_lt.mp K).1]

#print axioms qSchwMode_master
#print axioms qSchwMode_positive
end
end AdS4CFT3.Scalar.Thermal
