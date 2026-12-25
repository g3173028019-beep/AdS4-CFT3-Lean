import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalPartnerSingleBridge
/-!
# Actual analytic partner UV slope through the extremal threshold

The endpoint derivative is read from the same compact
threshold field's optical numerator integral. Uniform
global amplitude and phase caps give holomorphy in the
open causal half-plane and relative continuity at every
closed causal frequency, including zero.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma threshold_weight_boundary (s:ℂ):w 3 s 1=1:=by simp [w,phase,depth]
lemma threshold_p_boundary:p 3 1=1:=by simp [p,f]

lemma threshold_weight_cap {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Ioc 0 1):
    ‖w 3 s x‖≤1:=by
  have A:=ext_weight_order S X (show (1:ℝ)∈Ioc 0 1 by norm_num) X.2
  simpa [threshold_weight_boundary] using A

lemma threshold_selected_cap_uniform (H:ℂ) {s:ℂ} (S:s∈closedRight) {x:ℝ} (X:x∈Icc 0 1):
    ‖thresholdSelected H s x‖≤thresholdAmplitudeCap H:=by
  have P:=threshold_solution_cap S (threshold_selected_spec H S) x X
  exact P.trans (mul_le_mul_of_nonneg_left (threshold_weight_le X.2) (by positivity))

lemma threshold_selected_driving_cap (H:ℂ) {s:ℂ} (S:s∈closedRight) {y:ℝ} (Y:y∈Ioc 0 1):
    ‖driving 0 1 (w 3 s) opticalPartnerLoad (thresholdSelected H s) y‖≤8*thresholdAmplitudeCap H:=by
  simp only [driving,trim,if_pos Y,norm_mul]
  have A:=threshold_weight_cap S Y
  have B:‖opticalPartnerLoad y‖≤8:=(optical_partner_weight_bound ⟨Y.1.le,Y.2⟩).trans (by linarith [Y.2])
  have C:=threshold_selected_cap_uniform H S ⟨Y.1.le,Y.2⟩
  have H0:0≤thresholdAmplitudeCap H:=by unfold thresholdAmplitudeCap;positivity [weight_pos thresholdRate 0 1]
  exact (mul_le_mul A (mul_le_mul B C (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans_eq (by ring)

def thresholdUVField (H:ℂ) (s:ℂ):ℂ:=thresholdSelected H s 1
def thresholdUVSlope (H:ℂ) (s:ℂ):ℂ:=thresholdSlope s (thresholdSelected H s) 1

lemma threshold_slope_is_true_integral (H s:ℂ):
    thresholdUVSlope H s=inner 0 1 (w 3 s) opticalPartnerLoad (thresholdSelected H s) 1:=by
  unfold thresholdUVSlope thresholdSlope thresholdMomentum
  rw [threshold_weight_boundary,threshold_p_boundary]
  simp

theorem threshold_UV_field_hol (H:ℂ):DifferentiableOn ℂ (thresholdUVField H) openRight:=
  threshold_selected_hol H (by norm_num)
theorem threshold_UV_field_closed (H:ℂ):ContinuousOn (thresholdUVField H) closedRight:=
  threshold_selected_closed H (by norm_num)

theorem threshold_UV_slope_hol (H:ℂ):DifferentiableOn ℂ (thresholdUVSlope H) openRight:=by
  have E:thresholdUVSlope H=fun s=>inner 0 1 (w 3 s) opticalPartnerLoad (thresholdSelected H s) 1:=
    funext (threshold_slope_is_true_integral H)
  rw [E]
  apply Jost.holomorphic_interval (show (0:ℝ)≤1 by norm_num) openRight_open (M:=8*thresholdAmplitudeCap H)
  · intro s S
    exact (optical_partner_patch (open_closed S)).driving_meas (threshold_selected_spec H (open_closed S)).continuous.continuousOn
  · intro y Y
    simp only [driving,trim,if_pos Y]
    exact ((weight_param 3 y).differentiableOn.fun_mul ((threshold_selected_hol H ⟨Y.1.le,Y.2⟩).const_mul (opticalPartnerLoad y)))
  · intro s S y Y;exact threshold_selected_driving_cap H (open_closed S) Y

theorem threshold_UV_slope_closed (H:ℂ):ContinuousOn (thresholdUVSlope H) closedRight:=by
  have E:thresholdUVSlope H=fun s=>inner 0 1 (w 3 s) opticalPartnerLoad (thresholdSelected H s) 1:=
    funext (threshold_slope_is_true_integral H)
  rw [E]
  intro v V
  unfold Jost.inner
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>8*thresholdAmplitudeCap H)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact ((optical_partner_patch S).driving_meas (threshold_selected_spec H S).continuous.continuousOn).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro y Y
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at Y
    exact threshold_selected_driving_cap H S Y
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro y Y
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at Y
    simp only [driving,trim,if_pos Y]
    exact ((weight_param 3 y).continuous.continuousOn.fun_mul
      ((continuousOn_const.mul (threshold_selected_closed H ⟨Y.1.le,Y.2⟩)))) v V

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
