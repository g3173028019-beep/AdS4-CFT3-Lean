import AdS4CFT3.DiskQESAngularOrthogonalDualCurrentSum
import AdS4CFT3.DiskQESAngularIndependentGeneralCompactSourceCertificate

/-!
# Strict physical dual certificate for a general continuous independent source without radial compact support
The given source is allowed to extend to the rim and
degenerate axis, provided it is jointly continuous
with a finite physical chart bound. Split into its
actual circular mean and mean-zero residual. The
radial tail-current handles both physical endpoints,
while the true angular primitive's periodic Green
identity has no radial boundary term. Their actual
weighted orthogonal current sum balances the full
independent state. The same explicit strict smallness
condition holds, now with no radial support restriction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_general_prescribed_noncompact_source_strict_certificate {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    {M : ℝ} (M0 : 0≤M) (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : generalPrescribedSourceSaturationBound eps M<1):
    ∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H Q (actualPrescribedContinuousStateForce C) eps k ∧
      ∀ᵐx ∂diskMeasure,1-generalPrescribedSourceSaturationBound eps M≤actualWeakDualGap k x := by
  have T0:(eps*M)^2+(4/27)*(4*π*|eps| * M)^2<1:=T
  have C0:eps*M<1:=by
    apply (sq_lt_sq₀ (mul_nonneg E.le M0) zero_le_one).mp
    nlinarith only [T0,sq_nonneg (4*π*|eps| * M)]
  let D:=actual_prescribed_noncompact_small_radial_mean_model C M0 U E.le C0
  let F0:=prescribedMeanZeroRemainder F
  have C1:Continuous F0:=actual_prescribed_mean_zero_remainder_continuous C
  have P1:CirclePeriodicGraph (compactChartGraph F0):=actual_prescribed_mean_zero_remainder_periodic P
  have Z1:∀t:ℝ,(∫η in (0:ℝ)..2*π,F0 (t,η))=0:=actual_prescribed_mean_zero_remainder_integral C
  have U1:∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F0 (t,φ)|≤2*M:=
    fun t X φ Y=>actual_prescribed_mean_zero_remainder_bound C M0 (U t X) Y
  have T1:(4/27)*(2*π*|eps| *(2*M))^2<1:=by
    rw [show 2*π*|eps| *(2*M)=4*π*|eps| * M by ring]
    nlinarith only [T0,sq_nonneg (eps*M)]
  let jr:=radialAffinePhysicalDualCurrent D
  let ja:=actualMeanZeroNoncompactAngularDualCurrent C1 eps
  have JR:=actual_radial_affine_dual_certificate_any_reference H Q D E
  obtain ⟨JA,_⟩:=actual_noncompact_mean_zero_strict_dual_certificate C1 P1 Z1 (mul_nonneg (by norm_num) M0) U1 H Q eps T1
  have RG:=actual_radial_affine_dual_quantitative_saturation D
  obtain ⟨_,RA⟩:=actual_radial_affine_dual_current_representatives D
  have AR:=actual_mean_zero_noncompact_current_radial_zero C1 eps
  have D0:=actual_prescribed_noncompact_radial_mean_norm C M0 U
  have D1:(eps*radialAffineSourceNorm (prescribedCircularMean F))^2≤(eps*M)^2:=
    pow_le_pow_left₀ (mul_nonneg E.le (radial_affine_source_norm_nonneg _)) (mul_le_mul_of_nonneg_left D0 E.le) 2
  have R0:∀ᵐx ∂diskMeasure,x.1^2*((jr 0 x)^2+(jr 1 x)^2)≤(eps*M)^2:=RG.mono (fun _ X=>X.trans D1)
  have A0:=actual_mean_zero_noncompact_current_saturation C1 (mul_nonneg (by norm_num) M0) U1 eps
  have A1:∀ᵐx ∂diskMeasure,x.1^2*((ja 0 x)^2+(ja 1 x)^2)≤(4/27)*(4*π*|eps| * M)^2:=by
    filter_upwards [A0] with x X
    rwa [show 2*π*|eps| *(2*M)=4*π*|eps| * M by ring] at X
  obtain ⟨J,G⟩:=actual_radial_angular_dual_current_sum_certificate H Q eps JR JA RA AR R0 A1 T.le
  refine ⟨jr+ja,?_,G⟩
  rwa [actual_prescribed_noncompact_force_decomposition C D] at J

#print axioms actual_general_prescribed_noncompact_source_strict_certificate
end AdS4CFT3.DiskQES.Angular
