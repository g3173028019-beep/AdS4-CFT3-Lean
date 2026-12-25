import AdS4CFT3.DiskQESAngularRadialGeneralStateQES

/-!
# Actual physical radial profile moment, including its angular normalization
A prescribed radial L² profile gives a nonlocal
rank-one state entropy kernel on physical disk heights.
Its radial moment is the genuine radial-measure integral,
and the full physical disk inner product with that
profile is exactly 2π times the radial moment. Both
the actual radial moment and its differences are bounded
in the closed uniform height chart by the profile's
actual radial L² norm.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem radial_closed_height_memLp (v : RadialClosedHeight):
    MemLp (radialClosedHeightExtension v) 2 RadialChartMeasure := by
  simpa only [one_mul] using radial_closed_height_extension_scaled_L2 v 1

theorem radial_closed_height_L2_bound (v : RadialClosedHeight):
    radialAffineSourceNorm (radialClosedHeightExtension v)≤‖v‖ := by
  simpa only [one_mul,abs_one] using radial_closed_height_extension_scaled_L2_bound v 1

def radialProfileDiskL2 {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure):DiskGradientL2 :=
  (H.comp_fst fullCircleVolume).toLp (fun x:ℝ×ℝ=>P x.1)

def radialProfileMoment (P : ℝ→ℝ) (v : RadialClosedHeight):ℝ :=
  ∫t,P t*radialClosedHeightExtension v t ∂RadialChartMeasure

theorem radial_profile_moment_bound {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure)
    (v : RadialClosedHeight):
    |radialProfileMoment P v|≤radialAffineSourceNorm P*‖v‖ := by
  have V:=radial_closed_height_memLp v
  unfold radialProfileMoment
  rw [←actual_L2_inner_real_measure H V]
  have A:=abs_real_inner_le_norm (H.toLp P) (V.toLp (radialClosedHeightExtension v))
  rw [←radial_source_norm_actual_L2 H,←radial_source_norm_actual_L2 V] at A
  exact A.trans (mul_le_mul_of_nonneg_left (radial_closed_height_L2_bound v) (radial_affine_source_norm_nonneg _))

theorem radial_profile_moment_difference {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure)
    (v w : RadialClosedHeight):
    radialProfileMoment P v-radialProfileMoment P w=radialProfileMoment P (v-w) := by
  have I:Integrable (fun t=>P t*radialClosedHeightExtension v t) RadialChartMeasure:=
    H.integrable_mul (radial_closed_height_memLp v)
  have J:Integrable (fun t=>P t*radialClosedHeightExtension w t) RadialChartMeasure:=
    H.integrable_mul (radial_closed_height_memLp w)
  unfold radialProfileMoment
  rw [←integral_sub I J]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    change P t*radialClosedHeightExtension v t-P t*radialClosedHeightExtension w t=P t*radialClosedHeightExtension (v-w) t
    rw [radial_closed_height_extension_sub,mul_sub]

theorem radial_profile_actual_disk_moment {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure)
    (v : RadialClosedHeight):
    inner ℝ (radialProfileDiskL2 H) (radialClosedHeightDiskL2 v)=2*π*radialProfileMoment P v := by
  have H0:MemLp (fun x:ℝ×ℝ=>P x.1) 2 diskMeasure:=H.comp_fst fullCircleVolume
  have V:=radial_closed_height_disk_memLp v
  unfold radialProfileDiskL2 radialClosedHeightDiskL2 radialProfileMoment
  rw [actual_L2_inner_real H0 V]
  have I:Integrable (fun x:ℝ×ℝ=>P x.1*radialClosedHeightExtension v x.1)
      (RadialChartMeasure.prod fullCircleVolume):=H0.integrable_mul V
  change (∫x,P x.1*radialClosedHeightExtension v x.1 ∂RadialChartMeasure.prod fullCircleVolume)=_
  rw [integral_prod _ I,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    change (∫_:ℝ,P t*radialClosedHeightExtension v t ∂fullCircleVolume)=2*π*(P t*radialClosedHeightExtension v t)
    rw [integral_const,smul_eq_mul,full_circle_real_mass]

theorem radial_source_scaled_memLp {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure) (a : ℝ):
    MemLp (fun t=>a*P t) 2 RadialChartMeasure := H.const_mul a

theorem radial_source_norm_scaled {P : ℝ→ℝ} (H : MemLp P 2 RadialChartMeasure) (a : ℝ):
    radialAffineSourceNorm (fun t=>a*P t)=|a| *radialAffineSourceNorm P := by
  rw [radial_source_norm_actual_L2 (radial_source_scaled_memLp H a),radial_source_norm_actual_L2 H]
  change ‖(H.const_smul a).toLp (a • P)‖=_
  rw [MemLp.toLp_const_smul,norm_smul,Real.norm_eq_abs]

#print axioms radial_profile_moment_bound
#print axioms radial_profile_actual_disk_moment
#print axioms radial_source_norm_scaled
end AdS4CFT3.DiskQES.Angular
