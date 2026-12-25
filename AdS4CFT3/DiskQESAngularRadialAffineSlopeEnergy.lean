import AdS4CFT3.DiskQESAngularRadialAffineActualSlope

/-!
# Actual finite-energy and endpoint-integrable nonlinear radial slope
The uniformly subcritical natural current produces a
genuine inverse nonlinear slope. Its actual physical
quadratic energy is at most a²t²/δ, a=ε‖F‖₂ and
δ=1−a²>0. The slope behaves as O(t²) at the vacuum rim,
while the genuine degenerating axis admits the integrable
envelope O((1−t)^(-1/2)). Hence the exact radial height
can reach the actual regular axial endpoint without
requiring a global bounded-slope or coercive-area premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialAffineSlopeEnergyScale (eps : ℝ) (F : ℝ→ℝ):ℝ :=
  (eps*radialAffineSourceNorm F)/sqrt (radialAffineSmallSourceGap eps F)

theorem radial_affine_slope_energy_scale_nonneg {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    0≤radialAffineSlopeEnergyScale eps F :=
  div_nonneg (mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg F)) (sqrt_nonneg _)

theorem radial_affine_actual_slope_energy_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialWeight t*(radialAffineChartSlope eps F t)^2≤(radialAffineSlopeEnergyScale eps F)^2*t^2 := by
  have D:=small_radial_affine_gap_pos S
  have G:=radial_affine_current_uniform_gap S.epsNonneg S.sourceL2 T
  rw [radial_affine_chart_slope_interior T]
  apply (exact_radial_inverse_energy_gap_bound T D G).trans
  have A:=div_le_div_of_nonneg_right (radial_affine_current_energy_bound S.epsNonneg S.sourceL2 T) D.le
  unfold radialAffineSlopeEnergyScale
  rw [div_pow,sq_sqrt D.le]
  exact A.trans_eq (by ring)

theorem radial_affine_actual_slope_pointwise_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    |radialAffineChartSlope eps F t|≤radialAffineSlopeEnergyScale eps F*t^2/sqrt (1-t) := by
  let L:=radialAffineSlopeEnergyScale eps F
  let d:=radialAffineChartSlope eps F t
  have L0:0≤L:=radial_affine_slope_energy_scale_nonneg S
  have P:radialWeight t*t^2=(1-t)*(1+t):=by
    unfold radialWeight ang
    field_simp [T.1.ne'] <;>ring
  have A:=radial_affine_actual_slope_energy_bound S T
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

theorem radial_affine_actual_slope_global_envelope {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖radialAffineChartSlope eps F t‖≤radialAffineSlopeEnergyScale eps F*(1-t)^(-(1/2:ℝ)) := by
  rw [Real.norm_eq_abs,rpow_neg (sub_nonneg.mpr T.2.le),←sqrt_eq_rpow,←div_eq_mul_inv]
  apply (radial_affine_actual_slope_pointwise_bound S T).trans
  exact div_le_div_of_nonneg_right (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ T.1.le T.2.le : t^2≤1)
      (radial_affine_slope_energy_scale_nonneg S)) (sqrt_nonneg _)

theorem radial_affine_actual_slope_interval_integrable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):IntervalIntegrable (radialAffineChartSlope eps F) volume 0 1 := by
  have I:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun t:ℝ=>(1-t)^(-(1/2:ℝ))) volume 0 1:=by
    simpa using (I.comp_sub_left 1).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at J ⊢
  apply (J.const_mul (radialAffineSlopeEnergyScale eps F)).mono'
    ((radial_affine_chart_slope_measurable S).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  exact radial_affine_actual_slope_global_envelope S T

theorem radial_affine_actual_slope_uv_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (T1 : t≤1/2):
    ‖radialAffineChartSlope eps F t‖≤2*radialAffineSlopeEnergyScale eps F*t^2 := by
  rw [Real.norm_eq_abs]
  have R:=radial_affine_actual_slope_pointwise_bound S T
  have G:1/2≤sqrt (1-t):=by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (sqrt_nonneg _)).mp
    rw [sq_sqrt (sub_nonneg.mpr T.2.le)]
    linarith
  apply R.trans
  exact (div_le_div_of_nonneg_left (mul_nonneg (radial_affine_slope_energy_scale_nonneg S) (sq_nonneg t))
    (by norm_num) G).trans_eq (by ring)

#print axioms radial_affine_actual_slope_energy_bound
#print axioms radial_affine_actual_slope_interval_integrable
#print axioms radial_affine_actual_slope_uv_bound
end AdS4CFT3.DiskQES.Angular
