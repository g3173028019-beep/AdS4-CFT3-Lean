import AdS4CFT3.DiskQESAngularNoncompactAngularDualCertificate
import AdS4CFT3.DiskQESAngularPrescribedSourceRadialMeanModel

/-!
# Actual noncompact-in-depth radial mean source and full force decomposition
The continuous circular mean of a general independent
continuous periodic source need not vanish at the UV
rim or degenerate axis. Its true radial L² norm is
still ≤M from the actual physical chart bound. The
existing physical tail-current construction deals
with the endpoints exactly. The genuine measured
radial force plus the noncompact angular remainder
force is exactly the original real disk L² source.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure RadialChartMeasure:=by unfold RadialChartMeasure;infer_instance

theorem actual_prescribed_noncompact_radial_mean_memLp {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    MemLp (prescribedCircularMean F) 2 RadialChartMeasure := by
  apply (memLp_const M).mono' (actual_prescribed_circular_mean_continuous C).measurable.aestronglyMeasurable
  unfold RadialChartMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t X
  rw [Real.norm_eq_abs]
  exact actual_prescribed_circular_mean_bound C M0 (U t (Ioo_subset_Icc_self X))

theorem actual_prescribed_noncompact_radial_mean_norm {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    radialAffineSourceNorm (prescribedCircularMean F)≤M := by
  have A:=actual_prescribed_noncompact_radial_mean_memLp C M0 U
  have I:Integrable (fun t=>prescribedCircularMean F t^2) RadialChartMeasure:=A.integrable_sq
  have B:Integrable (fun _:ℝ=>M^2) RadialChartMeasure:=integrable_const _
  have E:(∫t,prescribedCircularMean F t^2 ∂RadialChartMeasure)≤M^2:=by
    have C0:∀ᵐt ∂RadialChartMeasure,prescribedCircularMean F t^2≤M^2:=by
      unfold RadialChartMeasure
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t X
      have D:=pow_le_pow_left₀ (abs_nonneg _) (actual_prescribed_circular_mean_bound C M0 (U t (Ioo_subset_Icc_self X))) 2
      rwa [sq_abs] at D
    apply (integral_mono_ae I B C0).trans_eq
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  unfold radialAffineSourceNorm
  exact (sqrt_le_sqrt E).trans_eq (sqrt_sq M0)

theorem actual_prescribed_noncompact_small_radial_mean_model {F : ℝ×ℝ→ℝ} (C : Continuous F)
    {M : ℝ} (M0 : 0≤M) (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {eps : ℝ} (E : 0≤eps) (T : eps*M<1):SmallRadialAffineState eps (prescribedCircularMean F) := by
  have A:=actual_prescribed_circular_mean_continuous C
  exact ⟨actual_prescribed_noncompact_radial_mean_memLp C M0 U,A.measurable,fun t _=>A.continuousAt,E,
    (mul_le_mul_of_nonneg_left (actual_prescribed_noncompact_radial_mean_norm C M0 U) E).trans_lt T⟩

theorem actual_prescribed_noncompact_force_decomposition {F : ℝ×ℝ→ℝ} (C : Continuous F) {eps : ℝ}
    (R : SmallRadialAffineState eps (prescribedCircularMean F)):
    radialAffineDiskForce R+actualPrescribedContinuousStateForce (actual_prescribed_mean_zero_remainder_continuous C)=
      actualPrescribedContinuousStateForce C := by
  let z:=radialAffineDiskForce R
  let w:=actualPrescribedContinuousStateForce (actual_prescribed_mean_zero_remainder_continuous C)
  let u:=actualPrescribedContinuousStateForce C
  have A:(z:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] (fun x=>prescribedCircularMean F x.1):=
    (radial_affine_disk_source_memLp R).coeFn_toLp
  have B:(w:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] prescribedMeanZeroRemainder F:=
    (actual_prescribed_continuous_source_disk_memLp (actual_prescribed_mean_zero_remainder_continuous C)).coeFn_toLp
  have C0:(u:ℝ×ℝ→ℝ)=ᵐ[diskMeasure] F:=(actual_prescribed_continuous_source_disk_memLp C).coeFn_toLp
  change z+w=u
  apply Lp.ext
  filter_upwards [A,B,C0,Lp.coeFn_add z w] with x U V W T
  rw [T,Pi.add_apply,U,V,W]
  unfold prescribedMeanZeroRemainder
  ring

#print axioms actual_prescribed_noncompact_small_radial_mean_model
#print axioms actual_prescribed_noncompact_force_decomposition
end AdS4CFT3.DiskQES.Angular
