import AdS4CFT3.DiskQESAngularInfiniteCubicMeanCurrent
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Genuine regular zero-mode primitive of the infinite mixed cubic source

The actual angular mean slope has globally integrable
endpoint behavior. Its radial weight controls the strength
near the physical axis by (1−t)^{-1/2}, sufficient for a
finite primitive, whereas the true UV slope is O(t³)
because the nonlinear multiplier contains t² and the
radial weight grows as t^{-2}. The actual clamped radial
primitive is continuous through both ends, differentiable
on the interior with exactly that mean slope, and has the
true UV cubic trace bound needed for a physical graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def diskCubicMeanSlope (h : ℝ→ℝ→ℝ) : ℝ→ℝ := by
  classical
  exact (Ioo (0:ℝ) 1).piecewise (actualCubicMeanSlope h) 0

theorem disk_cubic_mean_slope_on_chart (h : ℝ→ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    diskCubicMeanSlope h t=actualCubicMeanSlope h t := by
  classical
  unfold diskCubicMeanSlope
  simp [Set.piecewise,T]

theorem disk_cubic_mean_slope_outside (h : ℝ→ℝ→ℝ) {t : ℝ} (T : t∉Ioo (0:ℝ) 1):
    diskCubicMeanSlope h t=0 := by
  classical
  unfold diskCubicMeanSlope
  simp [Set.piecewise,T]

theorem disk_cubic_mean_slope_measurable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):
    Measurable (diskCubicMeanSlope (infiniteClosedGraph n α j)) := by
  classical
  unfold diskCubicMeanSlope
  have V:ContinuousOn (actualCubicMeanSlope (infiniteClosedGraph n α j)) (Ioo (0:ℝ) 1):=
    fun t T=>(infinite_actual_cubic_mean_slope_derivative H α T).continuousAt.continuousWithinAt
  exact V.measurable_piecewise continuousOn_const measurableSet_Ioo

theorem physical_radial_weight_ge_axis_gap {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    1-t≤radialWeight t := by
  unfold radialWeight ang
  apply (le_div_iff₀ (sq_pos_of_pos T.1)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr T.2.le)
    (show 0≤1+t-t^2 by nlinarith only [T.1,T.2,mul_nonneg T.1.le (sub_nonneg.mpr T.2.le)])]

theorem cubic_mean_slope_global_integrable_bound {h : ℝ→ℝ→ℝ} {B : ℝ}
    (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ‖diskCubicMeanSlope h t‖≤B*sqrt (2*B)*(1-t)^(-(1/2:ℝ)) := by
  rw [disk_cubic_mean_slope_on_chart h T,Real.norm_eq_abs]
  have A:0≤B*sqrt (2*B):=mul_nonneg B0 (sqrt_nonneg _)
  have G:0<sqrt (1-t):=sqrt_pos.mpr (sub_pos.mpr T.2)
  have W:=sqrt_le_sqrt (physical_radial_weight_ge_axis_gap T)
  have U:t^2≤1:=pow_le_one₀ T.1.le T.2.le
  have K:= (actual_cubic_mean_slope_energy_bound B0 D T).1
  calc
    _≤t^2*B*sqrt (2*B)/sqrt (radialWeight t):=K
    _≤t^2*B*sqrt (2*B)/sqrt (1-t):=
      div_le_div_of_nonneg_left (by positivity) G W
    _≤B*sqrt (2*B)/sqrt (1-t):=
      div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right U A]) G.le
    _=_:=by rw [show sqrt (1-t)=(1-t)^(1/2:ℝ) from sqrt_eq_rpow _,rpow_neg (sub_nonneg.mpr T.2.le),div_eq_mul_inv]

theorem disk_cubic_mean_slope_interval_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    IntervalIntegrable (diskCubicMeanSlope (infiniteClosedGraph n α j)) volume 0 1 := by
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have I:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun t:ℝ=>(1-t)^(-(1/2:ℝ))) volume 0 1:=by
    simpa using (I.comp_sub_left 1).symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at J ⊢
  apply (J.const_mul (infinitePhysicalEnergySup a b c M*sqrt (2*infinitePhysicalEnergySup a b c M))).mono'
    ((disk_cubic_mean_slope_measurable H.smooth α).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  exact cubic_mean_slope_global_integrable_bound B (fun x X=>actual_infinite_quad_uniform_bound H α X) T

def actualCubicMeanPrimitive (h : ℝ→ℝ→ℝ) (t : ℝ) :=
  ∫x in (0:ℝ)..infinitePhysicalClamp t,diskCubicMeanSlope h x

theorem actual_cubic_mean_primitive_continuous {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    Continuous (actualCubicMeanPrimitive (infiniteClosedGraph n α j)) := by
  have C0:ContinuousOn (fun t=>∫x in 0..t,diskCubicMeanSlope (infiniteClosedGraph n α j) x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' (disk_cubic_mean_slope_interval_integrable H α) (a:=(0:ℝ)) left_mem_uIcc
  have V:Continuous infinitePhysicalClamp:=by unfold infinitePhysicalClamp;fun_prop
  rw [←continuousOn_univ]
  exact C0.comp V.continuousOn (fun t _=>infinite_clamp_mem t)

theorem actual_cubic_mean_primitive_derivative {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (actualCubicMeanPrimitive (infiniteClosedGraph n α j))
      (actualCubicMeanSlope (infiniteClosedGraph n α j) t) t := by
  let h:=infiniteClosedGraph n α j
  have S:ContinuousAt (diskCubicMeanSlope h) t:=by
    apply (infinite_actual_cubic_mean_slope_derivative H.smooth α T).continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact disk_cubic_mean_slope_on_chart h X
  have I:IntervalIntegrable (diskCubicMeanSlope h) volume 0 t:=
    (disk_cubic_mean_slope_interval_integrable H α).mono_set (by
      rw [uIcc_of_le T.1.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right T.2.le)
  have F:=intervalIntegral.integral_hasDerivAt_right I (disk_cubic_mean_slope_measurable H.smooth α).stronglyMeasurable.stronglyMeasurableAtFilter S
  rw [disk_cubic_mean_slope_on_chart h T] at F
  apply F.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold actualCubicMeanPrimitive
  unfold infinitePhysicalClamp
  rw [min_eq_right X.2.le,max_eq_right X.1.le]

#print axioms disk_cubic_mean_slope_interval_integrable
#print axioms actual_cubic_mean_primitive_derivative
end AdS4CFT3.DiskQES.Angular
