import AdS4CFT3.DiskQESAngularRadialAffineTailBound
import AdS4CFT3.DiskQESNonradialCorrectedGraphResidual

/-!
# Actual prescribed small radial affine-state nonlinear slope
The supplied physical source is measured L², measurable,
and only required to be continuous at interior radial
depths. The genuine tail current is C¹ there by the
fundamental theorem of calculus. Its exact inverse
nonlinear area slope is differentiable on the actual
interior and measurable after endpoint extension.
These are genuine actual graph regularity conditions,
not merely a pointwise inverted formal expression.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

structure SmallRadialAffineState (eps : ℝ) (F : ℝ→ℝ) : Prop where
  sourceL2 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))
  sourceMeasurable : Measurable F
  sourceContinuous : ∀t∈Ioo (0:ℝ) 1,ContinuousAt F t
  epsNonneg : 0≤eps
  small : eps*radialAffineSourceNorm F<1

theorem small_radial_affine_gap_pos {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    0<radialAffineSmallSourceGap eps F :=
  radial_affine_small_source_gap_pos S.epsNonneg S.small

theorem small_radial_affine_actual_gap_pos {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0<exactRadialCurrentGap t (radialAffineStateCurrent eps F t) :=
  (small_radial_affine_gap_pos S).trans_le
    (radial_affine_current_uniform_gap S.epsNonneg S.sourceL2 T)

theorem radial_affine_source_interval_integrable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):IntervalIntegrable F volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (S.sourceL2.integrable (by norm_num))

theorem radial_affine_current_hasDerivAt {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialAffineStateCurrent eps F) (eps*F t) t := by
  have I:IntervalIntegrable F volume t 1:=(radial_affine_source_interval_integrable S).mono_set (by
    rw [uIcc_of_le T.2.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left T.1.le)
  have J:=intervalIntegral.integral_hasDerivAt_left I
    S.sourceMeasurable.stronglyMeasurable.stronglyMeasurableAtFilter (S.sourceContinuous t T)
  unfold radialAffineStateCurrent
  exact (J.const_mul (-eps)).congr_deriv (by ring)

def radialAffineNonlinearSlope (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ :=
  exactRadialInverseSlope t (radialAffineStateCurrent eps F t)

theorem radial_affine_nonlinear_slope_differentiable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (radialAffineNonlinearSlope eps F) t := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have G:=small_radial_affine_actual_gap_pos S T
  have J: DifferentiableAt ℝ (radialAffineStateCurrent eps F) t:=(radial_affine_current_hasDerivAt S T).differentiableAt
  have W:=radial_weight_diff T
  have K:DifferentiableAt ℝ (fun x=>exactRadialCurrentGap x (radialAffineStateCurrent eps F x)) t:=by
    unfold exactRadialCurrentGap
    exact (differentiableAt_const (c:=(1:ℝ))).sub (((differentiableAt_id.pow 2).mul (J.pow 2)).div W P.ne')
  have R:=K.sqrt G.ne'
  unfold radialAffineNonlinearSlope exactRadialInverseSlope
  exact J.div (W.mul R) (mul_pos P (sqrt_pos.mpr G)).ne'

def radialAffineChartSlope (eps : ℝ) (F : ℝ→ℝ):ℝ→ℝ :=
  (Ioo (0:ℝ) 1).piecewise (radialAffineNonlinearSlope eps F) 0

theorem radial_affine_chart_slope_interior {eps : ℝ} {F : ℝ→ℝ} {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialAffineChartSlope eps F t=radialAffineNonlinearSlope eps F t := by
  simp [radialAffineChartSlope,Set.piecewise,T]

theorem radial_affine_chart_slope_measurable {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):Measurable (radialAffineChartSlope eps F) := by
  unfold radialAffineChartSlope
  have C:ContinuousOn (radialAffineNonlinearSlope eps F) (Ioo (0:ℝ) 1):=
    fun t T=>(radial_affine_nonlinear_slope_differentiable S T).continuousAt.continuousWithinAt
  exact C.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem radial_affine_exact_slope_current {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    exactRadialAreaCurrent t (radialAffineChartSlope eps F t)=radialAffineStateCurrent eps F t := by
  rw [radial_affine_chart_slope_interior T]
  exact exact_radial_current_inverse T (small_radial_affine_actual_gap_pos S T)

#print axioms radial_affine_current_hasDerivAt
#print axioms radial_affine_exact_slope_current
end AdS4CFT3.DiskQES.Angular
