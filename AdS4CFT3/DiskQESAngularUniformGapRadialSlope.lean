import AdS4CFT3.DiskQESAngularGeneralRadialStateCurrent

/-!
# True inverse radial slope under a state-specific saturation gap

Unlike the earlier norm-small sufficient condition,
assume the actual tail current has a uniform physical
gap δ>0. The source can have arbitrarily large L² norm
provided its actual integrated tail remains subcritical.
The measured inverse slope is differentiable in the
interior, has finite exact quadratic energy, and has an
integrable physical endpoint envelope. These estimates
use the actual δ, not a fictitious area-to-H¹ bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialUniformGapScale (eps δ : ℝ) (F : ℝ→ℝ):ℝ:=eps*radialAffineSourceNorm F/sqrt δ

theorem general_radial_current_derivative {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialAffineStateCurrent eps F) (eps*F t) t := by
  have I:=radial_affine_source_interval_integrable (radial_reference_small_state S)
  have L:IntervalIntegrable F volume t 1:=I.mono_set (by
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left T.1.le)
  have J:=intervalIntegral.integral_hasDerivAt_left L
    S.sourceMeasurable.stronglyMeasurable.stronglyMeasurableAtFilter (S.sourceContinuous t T)
  unfold radialAffineStateCurrent
  exact (J.const_mul (-eps)).congr_deriv (by ring)

theorem general_radial_inverse_slope_differentiable {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (G : 0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    DifferentiableAt ℝ (radialAffineNonlinearSlope eps F) t := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have J: DifferentiableAt ℝ (radialAffineStateCurrent eps F) t:=(general_radial_current_derivative S eps T).differentiableAt
  have W:=radial_weight_diff T
  have K:DifferentiableAt ℝ (fun x=>exactRadialCurrentGap x (radialAffineStateCurrent eps F x)) t:=by
    unfold exactRadialCurrentGap
    exact (differentiableAt_const (c:=(1:ℝ))).sub (((differentiableAt_id.pow 2).mul (J.pow 2)).div W P.ne')
  unfold radialAffineNonlinearSlope exactRadialInverseSlope
  exact J.div (W.mul (K.sqrt G.ne')) (mul_pos P (sqrt_pos.mpr G)).ne'

theorem general_radial_inverse_slope_measurable {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) (G : ∀t∈Ioo (0:ℝ) 1,0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    Measurable (radialAffineChartSlope eps F) := by
  unfold radialAffineChartSlope
  have C:ContinuousOn (radialAffineNonlinearSlope eps F) (Ioo (0:ℝ) 1):=
    fun t T=>(general_radial_inverse_slope_differentiable S eps T (G t T)).continuousAt.continuousWithinAt
  exact C.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem radial_gap_scale_nonneg {F : ℝ→ℝ} {eps δ : ℝ} (E : 0≤eps):
    0≤radialUniformGapScale eps δ F:=
  div_nonneg (mul_nonneg E (radial_affine_source_norm_nonneg F)) (sqrt_nonneg _)

theorem actual_uniform_gap_radial_slope_energy {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Ioo (0:ℝ) 1)
    (G : δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    radialWeight t*(radialAffineChartSlope eps F t)^2≤(radialUniformGapScale eps δ F)^2*t^2 := by
  rw [radial_affine_chart_slope_interior T]
  apply (exact_radial_inverse_energy_gap_bound T D G).trans
  have A:=div_le_div_of_nonneg_right (radial_affine_current_energy_bound E S.sourceL2 T) D.le
  unfold radialUniformGapScale
  rw [div_pow,sq_sqrt D.le]
  exact A.trans_eq (by ring)

theorem actual_uniform_gap_radial_slope_envelope {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Ioo (0:ℝ) 1)
    (G : δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    |radialAffineChartSlope eps F t|≤radialUniformGapScale eps δ F*t^2/sqrt (1-t) := by
  let L:=radialUniformGapScale eps δ F
  let d:=radialAffineChartSlope eps F t
  have L0:0≤L:=radial_gap_scale_nonneg E
  have P:radialWeight t*t^2=(1-t)*(1+t):=by
    unfold radialWeight ang
    field_simp [T.1.ne'] <;>ring
  have A:=actual_uniform_gap_radial_slope_energy S E D T G
  change radialWeight t*d^2≤L^2*t^2 at A
  have B:=mul_le_mul_of_nonneg_right A (sq_nonneg t)
  rw [show radialWeight t*d^2*t^2=(radialWeight t*t^2)*d^2 by ring,P] at B
  have C:(1-t)*d^2≤(1-t)*(1+t)*d^2:=by
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr T.2.le) T.1.le) (sq_nonneg d)]
  have X:(1-t)*d^2≤L^2*t^4:=C.trans (B.trans_eq (by ring))
  change |d|≤L*t^2/sqrt (1-t)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,div_pow,mul_pow,sq_sqrt (sub_nonneg.mpr T.2.le)]
  exact (le_div_iff₀ (sub_pos.mpr T.2)).mpr (by nlinarith only [X])

theorem actual_uniform_gap_radial_slope_global_envelope {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Ioo (0:ℝ) 1)
    (G : δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    ‖radialAffineChartSlope eps F t‖≤radialUniformGapScale eps δ F*(1-t)^(-(1/2:ℝ)) := by
  rw [Real.norm_eq_abs,rpow_neg (sub_nonneg.mpr T.2.le),←sqrt_eq_rpow,←div_eq_mul_inv]
  apply (actual_uniform_gap_radial_slope_envelope S E D T G).trans
  exact div_le_div_of_nonneg_right (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le : t^2≤1)
      (radial_gap_scale_nonneg E)) (sqrt_nonneg _)

theorem actual_uniform_gap_radial_slope_integrable {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ : ℝ} (E : 0≤eps) (D : 0<δ)
    (G : ∀t∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):
    IntervalIntegrable (radialAffineChartSlope eps F) volume 0 1 := by
  have I:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun t:ℝ=>(1-t)^(-(1/2:ℝ))) volume 0 1:=by
    simpa using (I.comp_sub_left 1).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at J ⊢
  apply (J.const_mul (radialUniformGapScale eps δ F)).mono'
    ((general_radial_inverse_slope_measurable S eps fun t T=>D.trans_le (G t T)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  exact actual_uniform_gap_radial_slope_global_envelope S E D T (G t T)

#print axioms actual_uniform_gap_radial_slope_energy
#print axioms actual_uniform_gap_radial_slope_integrable
end AdS4CFT3.DiskQES.Angular
