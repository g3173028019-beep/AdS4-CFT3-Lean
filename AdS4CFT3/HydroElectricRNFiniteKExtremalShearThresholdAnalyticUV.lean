import AdS4CFT3.HydroElectricRNFiniteKExtremalShearThresholdSource
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdUV
/-!
# Actual extremal shear UV response with a removable source zero

The normalized shear source factor and true boundary
derivative are regular functions on the complete closed
causal half-plane. Both follow from the same actual
uniform threshold field. Their exact static value is one.
Consequently the appropriately source-normalized master
slope has a genuine finite analytic threshold limit.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma shear_threshold_selected_cap (H:ℂ) {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Icc 0 1):
    ‖shearThresholdSelected H s x‖ ≤ shearThresholdAmplitudeCap H:=by
  have P:=shear_threshold_solution_cap S (shear_threshold_selected_spec H S) x X
  exact P.trans (mul_le_mul_of_nonneg_left (shear_threshold_weight_le X.2) (by positivity))

lemma shear_threshold_integral_hol:
    DifferentiableOn ℂ (fun s=>∫u in (0:ℝ)..1,shearThresholdIncoming s u) openRight:=by
  apply Jost.holomorphic_interval (show (0:ℝ)≤1 by norm_num) openRight_open (M:=shearThresholdAmplitudeCap 1)
  · intro s S
    exact (((shear_threshold_selected_spec 1 (open_closed S)).continuous).comp (continuous_const.sub continuous_id)).measurable
  · intro u U
    exact shear_threshold_selected_hol 1 (FiniteKStability.reverse_maps ⟨U.1.le,U.2⟩)
  · intro s S u U
    exact shear_threshold_selected_cap 1 (open_closed S) (FiniteKStability.reverse_maps ⟨U.1.le,U.2⟩)

lemma shear_threshold_integral_closed:
    ContinuousOn (fun s=>∫u in (0:ℝ)..1,shearThresholdIncoming s u) closedRight:=by
  intro v V
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>shearThresholdAmplitudeCap 1)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact (((shear_threshold_selected_spec 1 S).continuous).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro u U
    rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at U
    exact shear_threshold_selected_cap 1 S (FiniteKStability.reverse_maps ⟨U.1.le,U.2⟩)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u U
    rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at U
    exact shear_threshold_selected_closed 1 (FiniteKStability.reverse_maps ⟨U.1.le,U.2⟩) v V

theorem shear_threshold_source_factor_regular:
    DifferentiableOn ℂ shearThresholdSourceFactor openRight∧ContinuousOn shearThresholdSourceFactor closedRight:=
  ⟨((differentiableOn_const 1).sub shear_threshold_integral_hol).const_mul 2,
    (continuousOn_const.sub shear_threshold_integral_closed).const_mul 2⟩

lemma shear_load_cap {x:ℝ} (X:x∈Icc 0 1):‖load 3 0 (c0 3) x‖≤12:=by
  rw [homogeneous_shear_load,norm_mul,norm_mul,show ‖(-12:ℂ)‖=12 by norm_num,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg X.1,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr X.2)]
  nlinarith [sq_nonneg x]

lemma shear_selected_driving_cap {s:ℂ} (S:s∈closedRight) {y:ℝ} (Y:y∈Ioc 0 1):
    ‖driving 0 1 (w 3 s) (load 3 0 (c0 3)) (shearThresholdSelected 1 s) y‖≤12*shearThresholdAmplitudeCap 1:=by
  simp only [driving,trim,if_pos Y,norm_mul]
  have A:=threshold_weight_cap S Y
  have B:=shear_load_cap ⟨Y.1.le,Y.2⟩
  have C:=shear_threshold_selected_cap 1 S ⟨Y.1.le,Y.2⟩
  exact (mul_le_mul A (mul_le_mul B C (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans_eq (by ring)

def shearThresholdRawSlope (s:ℂ):ℂ:=shearThresholdIncomingD s 0
def shearThresholdNormalizedSlope (s:ℂ):ℂ:=shearThresholdRawSlope s/shearThresholdSourceFactor s

lemma shear_raw_slope_integral (s:ℂ):
    shearThresholdRawSlope s= -inner 0 1 (w 3 s) (load 3 0 (c0 3)) (shearThresholdSelected 1 s) 1:=by
  unfold shearThresholdRawSlope shearThresholdIncomingD axialReverseSlope axialFilledSlope
  simp only [sub_zero,if_neg one_ne_zero]
  unfold axialQ axialJ
  simp [threshold_p_boundary,threshold_weight_boundary]

theorem shear_raw_slope_hol:DifferentiableOn ℂ shearThresholdRawSlope openRight:=by
  have E:shearThresholdRawSlope=fun s=> -inner 0 1 (w 3 s) (load 3 0 (c0 3)) (shearThresholdSelected 1 s) 1:=
    funext shear_raw_slope_integral
  rw [E]
  apply DifferentiableOn.neg
  apply Jost.holomorphic_interval (show (0:ℝ)≤1 by norm_num) openRight_open (M:=12*shearThresholdAmplitudeCap 1)
  · intro s S
    obtain ⟨M,P⟩:=axial_ext_patch 0 (c0 3) (open_closed S)
    exact P.driving_meas (shear_threshold_selected_spec 1 (open_closed S)).continuous.continuousOn
  · intro y Y
    simp only [driving,trim,if_pos Y]
    exact ((weight_param 3 y).differentiableOn.fun_mul
      ((shear_threshold_selected_hol 1 ⟨Y.1.le,Y.2⟩).const_mul (load 3 0 (c0 3) y)))
  · intro s S y Y;exact shear_selected_driving_cap (open_closed S) Y

theorem shear_raw_slope_closed:ContinuousOn shearThresholdRawSlope closedRight:=by
  have E:shearThresholdRawSlope=fun s=> -inner 0 1 (w 3 s) (load 3 0 (c0 3)) (shearThresholdSelected 1 s) 1:=
    funext shear_raw_slope_integral
  rw [E]
  apply ContinuousOn.neg
  intro v V
  unfold Jost.inner
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>12*shearThresholdAmplitudeCap 1)
  · filter_upwards [self_mem_nhdsWithin] with s S
    obtain ⟨M,P⟩:=axial_ext_patch 0 (c0 3) S
    exact (P.driving_meas (shear_threshold_selected_spec 1 S).continuous.continuousOn).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro y Y
    rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at Y
    exact shear_selected_driving_cap S Y
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro y Y
    rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at Y
    simp only [driving,trim,if_pos Y]
    exact ((weight_param 3 y).continuous.continuousOn.fun_mul
      (continuousOn_const.mul (shear_threshold_selected_closed 1 ⟨Y.1.le,Y.2⟩))) v V

theorem shear_threshold_raw_slope_static:shearThresholdRawSlope 0=1:=by
  rw [shear_raw_slope_integral]
  unfold Jost.inner
  have E:(∫ y in (0:ℝ)..1,driving 0 1 (w 3 0) (load 3 0 (c0 3)) (shearThresholdSelected 1 0) y)=
      ∫ y in (0:ℝ)..1,(fp 3 (1-y):ℂ):=by
    apply intervalIntegral.integral_congr
    intro y Y
    rw [uIcc_of_le (by norm_num:(0:ℝ)≤1)] at Y
    rcases Y.1.eq_or_lt with h|h
    · subst y
      norm_num [driving,trim,fp]
    · simp only [driving,trim,if_pos (show y∈Ioc (0:ℝ) 1 from ⟨h,Y.2⟩),w,phase,w,neg_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
      rw [actual_extremal_shear_threshold_static Y]
      exact static_shear_load_derivative y
  rw [E]
  have D:∀y∈uIcc (0:ℝ) 1,HasDerivAt (fun x:ℝ=>-(p 3 x:ℂ)) (fp 3 (1-y):ℂ) y:=by
    intro y _
    convert (pD 3 y).ofReal_comp.neg using 1
    push_cast
    ring
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt D
    ((show Continuous (fun y:ℝ=>(fp 3 (1-y):ℂ)) by unfold fp;fun_prop).intervalIntegrable 0 1)
  rw [I]
  norm_num [p,f]

theorem shear_threshold_normalized_slope_regular:
    DifferentiableOn ℂ shearThresholdNormalizedSlope openRight∧ContinuousOn shearThresholdNormalizedSlope closedRight:=
  ⟨shear_raw_slope_hol.div shear_threshold_source_factor_regular.1 (fun s S=>shear_threshold_source_factor_nonzero (open_closed S)),
    shear_raw_slope_closed.div shear_threshold_source_factor_regular.2 (fun s S=>shear_threshold_source_factor_nonzero S)⟩

theorem shear_threshold_normalized_slope_static:shearThresholdNormalizedSlope 0=1:=by
  unfold shearThresholdNormalizedSlope
  rw [shear_threshold_source_factor_static,shear_threshold_raw_slope_static,div_one]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
