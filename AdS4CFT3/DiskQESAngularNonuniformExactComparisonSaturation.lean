import AdS4CFT3.DiskQESAngularNonuniformStateMeanCapacityNecessary
import AdS4CFT3.DiskQESAngularDualInverseFiniteAreaL1

/-!
# State-specific exact radial-plus-angular saturation certificate

For an arbitrary independent bounded continuous
periodic source, combine its literal circular-mean
tail current with the genuine periodic primitive of
the mean-zero remainder. Exact all-test balance holds
without either part being assumed small beforehand.
The combined saturation is the sum of the actual
radial tail fraction and t⁴(1−t²) times the squared
angular primitive. A genuine strict uniform bound
of this expression below one gives a strict feasible
dual, an exact finite physical entropy infimum and
finite-area/L¹ optimum, even when the coarser bound
based on the uniform force magnitude is not small.
No arbitrary nonlinear primal attainment is claimed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def actualNaturalNonuniformCurrent {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) (eps : ℝ):DiskEnergyHilbert:=
  generalRadialNaturalCurrent (prescribedCircularMeanRadialSource C M0 U) eps+
    actualMeanZeroNoncompactAngularDualCurrent (actual_prescribed_mean_zero_remainder_continuous C) eps

def actualNaturalNonuniformSaturation (F : ℝ×ℝ→ℝ) (eps : ℝ) (t φ : ℝ):ℝ:=
  radialActualSaturation eps (prescribedCircularMean F) t+
    t^4*(1-t^2)*(prescribedMeanZeroAngularCurrent (prescribedMeanZeroRemainder F) eps t φ)^2

theorem actual_natural_nonuniform_current_balance {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P0 : CirclePeriodicGraph (compactChartGraph F)) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (eps : ℝ)
    (u : periodicPhysicalClosure H P):
    inner ℝ (actualNaturalNonuniformCurrent C M0 U eps) u.1+
      eps*inner ℝ (actualPrescribedContinuousStateForce C) (periodicHeightOperator H P u)=0 := by
  let S:=prescribedCircularMeanRadialSource C M0 U
  have A:=general_radial_current_actual_balance H P S eps u
  have B:=actual_noncompact_angular_current_complete_balance (actual_prescribed_mean_zero_remainder_continuous C)
    (actual_prescribed_mean_zero_remainder_periodic P0) (actual_prescribed_mean_zero_remainder_integral C) eps H P u
  have D:generalRadialDiskForce S+actualPrescribedContinuousStateForce (actual_prescribed_mean_zero_remainder_continuous C)=
      actualPrescribedContinuousStateForce C:=actual_prescribed_noncompact_force_decomposition C (radial_reference_small_state S)
  unfold actualNaturalNonuniformCurrent
  rw [←D,inner_add_left,inner_add_left]
  linear_combination A+B

theorem actual_natural_nonuniform_saturation_exact {F : ℝ×ℝ→ℝ}
    (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) (eps : ℝ):
    actualWeakDualGap (actualNaturalNonuniformCurrent C M0 U eps)=ᵐ[diskMeasure]
      (fun x=>1-actualNaturalNonuniformSaturation F eps x.1 x.2) := by
  let S:=prescribedCircularMeanRadialSource C M0 U
  let F0:=prescribedMeanZeroRemainder F
  let C0:=actual_prescribed_mean_zero_remainder_continuous C
  let r:=generalRadialNaturalCurrent S eps
  let a:=actualMeanZeroNoncompactAngularDualCurrent C0 eps
  obtain ⟨R,A⟩:=general_radial_natural_current_representatives S eps
  have J:=actual_mean_zero_noncompact_current_radial_zero C0 eps
  have K:=actual_mean_zero_noncompact_current_angular_representative C0 eps
  filter_upwards [R,A,J,K,Lp.coeFn_add (r 0) (a 0),Lp.coeFn_add (r 1) (a 1),ae_actual_depth] with x R0 A0 J0 K0 Z W X
  unfold actualNaturalNonuniformCurrent actualWeakDualGap actualNaturalNonuniformSaturation radialActualSaturation
  change 1-x.1^2*(((r 0+a 0:DiskGradientL2) x)^2+((r 1+a 1:DiskGradientL2) x)^2)=_
  rw [Z,W,Pi.add_apply,Pi.add_apply,R0,A0,J0,K0,add_zero,zero_add]
  have P0:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have P1:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  rw [div_pow,div_pow,sq_sqrt P0.le,sq_sqrt P1.le]
  unfold angularWeight ang
  field_simp [P0.ne',X.1.ne',(ang_pos X).ne']

theorem actual_nonuniform_exact_saturation_certificate {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P0 : CirclePeriodicGraph (compactChartGraph F)) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (eps : ℝ)
    {δ : ℝ} (D : 0≤δ)
    (G : ∀ᵐx ∂diskMeasure,actualNaturalNonuniformSaturation F eps x.1 x.2≤1-δ):
    PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C) eps
      (actualNaturalNonuniformCurrent C M0 U eps) ∧
    ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap (actualNaturalNonuniformCurrent C M0 U eps) x := by
  have J:∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap (actualNaturalNonuniformCurrent C M0 U eps) x:=by
    filter_upwards [G,actual_natural_nonuniform_saturation_exact C M0 U eps] with x X R
    rw [R]
    linarith only [X]
  refine ⟨⟨?_,actual_natural_nonuniform_current_balance C P0 M0 U H P eps⟩,J⟩
  filter_upwards [J] with x X
  unfold actualWeakDualGap at X
  linarith only [D,X]

theorem actual_nonuniform_strict_exact_saturation_optimal_inverse {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P0 : CirclePeriodicGraph (compactChartGraph F)) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps δ : ℝ}
    (E : 0<eps) (D : 0<δ)
    (G : ∀ᵐx ∂diskMeasure,actualNaturalNonuniformSaturation F eps x.1 x.2≤1-δ):
    ∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C) eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C) eps k→
        actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) ∧
      Integrable (actualDualInverseAreaDensity j) diskMeasure ∧
      (∀i:Fin 2,Integrable (actualDualInverseComponent j i) diskMeasure) ∧
      sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P
        (actualAffineStateEntropy (actualPrescribedContinuousStateForce C)) u eps))= -actualWeakAreaDualCost j/eps := by
  let k:=actualNaturalNonuniformCurrent C M0 U eps
  obtain ⟨K,G0⟩:=actual_nonuniform_exact_saturation_certificate C P0 M0 U H P eps D.le G
  obtain ⟨j,⟨J,L⟩,_⟩:=actual_physical_affine_dual_minimum_exists_unique H P _ eps ⟨k,K⟩
  have A:=actual_optimal_dual_positive_gap_of_strict_feasible H P _ eps j k J K L D G0
  have B:=actual_strict_feasible_optimal_inverse_finite_area H P _ eps j k J K L D G0
  exact ⟨j,J,L,A,B,fun i=>actual_dual_inverse_component_L1_of_finite_area B i,
    actual_affine_physical_generalized_entropy_infimum_eq_dual H P _ E j J L⟩

#print axioms actual_nonuniform_strict_exact_saturation_optimal_inverse
end AdS4CFT3.DiskQES.Angular
