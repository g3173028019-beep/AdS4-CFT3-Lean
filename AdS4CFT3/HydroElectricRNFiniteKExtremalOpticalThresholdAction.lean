import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdKernel
/-!
# Actual compact partner threshold Volterra action

The clipped causal kernel vanishes for y≥x. Writing its
integral over one fixed compact interval proves radial
continuity even at the exact horizon and allows dominated
convergence in the whole frequency half-plane, including
zero. The same uniform bound gives a frequency-independent
weighted contraction estimate, with no shrinking frequency disk.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

lemma reverse_depth_C:ContinuousOn (fun x:ℝ=>depth 3 (1-x)) (Ioc 0 1):=by
  intro x X;exact (reverse_depth_derivative X).continuousAt.continuousWithinAt

lemma optical_gap_in_x_continuous {y:ℝ} (Y:y∈Ioc 0 1):
    ContinuousOn (fun x=>opticalGap x y) (Icc 0 1):=by
  have M:MapsTo (fun x:ℝ=>max x y) (Icc 0 1) (Ioc 0 1):=
    fun x X=>⟨Y.1.trans_le (le_max_right _ _),max_le X.2 Y.2⟩
  unfold opticalGap
  exact continuousOn_const.sub (reverse_depth_C.comp (continuous_id.max continuous_const).continuousOn M)

lemma optical_gap_in_y_continuous {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (opticalGap x) (Ioc 0 1):=by
  have M:MapsTo (fun y:ℝ=>max x y) (Ioc 0 1) (Ioc 0 1):=
    fun y Y=>⟨Y.1.trans_le (le_max_right _ _),max_le X.2 Y.2⟩
  unfold opticalGap
  exact reverse_depth_C.sub (reverse_depth_C.comp (continuous_const.max continuous_id).continuousOn M)

lemma optical_threshold_measurable (s:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    Measurable (opticalThresholdKernel s x):=by
  have C:ContinuousOn (fun y=>thresholdKernel s (opticalGap x y)*opticalPartnerLoad y) (Ioc 0 1):=
    ((threshold_kernel_depth_continuous s).comp_continuousOn (optical_gap_in_y_continuous X)).mul optical_partner_continuous.continuousOn
  exact C.measurable_piecewise continuousOn_const measurableSet_Ioc

lemma optical_threshold_radial_continuous (s:ℂ) (y:ℝ):
    ContinuousOn (fun x=>opticalThresholdKernel s x y) (Icc 0 1):=by
  by_cases Y:y∈Ioc (0:ℝ) 1
  · simpa only [opticalThresholdKernel,if_pos Y,Function.comp_apply] using
      ((threshold_kernel_depth_continuous s).comp_continuousOn (optical_gap_in_x_continuous Y)).mul_const (opticalPartnerLoad y)
  · simpa only [opticalThresholdKernel,if_neg Y] using (continuousOn_const:ContinuousOn (fun _ :ℝ=>(0:ℂ)) (Icc 0 1))

def thresholdDriving (s:ℂ) (h:ℝ→ℂ) (x y:ℝ):ℂ:=opticalThresholdKernel s x y*h y
def thresholdAction (s:ℂ) (h:ℝ→ℂ) (x:ℝ):ℂ:=∫ y in (0:ℝ)..1,thresholdDriving s h x y

lemma threshold_driving_measurable (s:ℂ) {h:ℝ→ℂ} (C:Continuous h) {x:ℝ} (X:x∈Icc 0 1):
    Measurable (thresholdDriving s h x):=(optical_threshold_measurable s X).mul C.measurable

lemma threshold_driving_cap {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} {x:ℝ} (X:x∈Icc 0 1)
    {B y:ℝ} (H:‖h y‖≤B):‖thresholdDriving s h x y‖≤8*B:=by
  unfold thresholdDriving
  rw [norm_mul]
  exact mul_le_mul (optical_threshold_uniform_bound S X y) H (norm_nonneg _) (by norm_num)

lemma threshold_driving_integrable {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h)
    {x:ℝ} (X:x∈Icc 0 1) {u v:ℝ} (uv:u≤v) (U:0≤u) (V:v≤1):
    IntervalIntegrable (thresholdDriving s h x) volume u v:=by
  obtain ⟨B,B0,H⟩:=slab_bdd (R:=0) (b:=1) C.continuousOn
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le uv).mpr
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne (threshold_driving_measurable s C X).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc u v) measurableSet_Ioc] with y Y
  exact threshold_driving_cap S X (H y ⟨U.trans_lt Y.1,Y.2.trans V⟩)

lemma threshold_action_truncate {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h)
    {x:ℝ} (X:x∈Icc 0 1):
    thresholdAction s h x=∫ y in (0:ℝ)..x,thresholdDriving s h x y:=by
  have I:=threshold_driving_integrable S C X X.1 le_rfl X.2
  have J:=threshold_driving_integrable S C X X.2 X.1 le_rfl
  have Z:(∫ y in x..1,thresholdDriving s h x y)=0:=by
    calc
      _=(∫ y in x..1,(0:ℂ)):=by
        apply intervalIntegral.integral_congr
        intro y Y
        rw [uIcc_of_le X.2] at Y
        unfold thresholdDriving
        rw [optical_threshold_zero_upstream s Y.1,zero_mul]
      _=0:=by simp
  unfold thresholdAction
  rw [←intervalIntegral.integral_add_adjacent_intervals I J,Z,add_zero]

@[simp] lemma threshold_action_zero (s:ℂ) (h:ℝ→ℂ):thresholdAction s h 0=0:=by
  unfold thresholdAction
  calc
    _=(∫ y in (0:ℝ)..1,(0:ℂ)):=by
      apply intervalIntegral.integral_congr
      intro y Y
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at Y
      unfold thresholdDriving
      rw [optical_threshold_zero_upstream s Y.1,zero_mul]
    _=0:=by simp

lemma threshold_action_radial_continuous {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h):
    ContinuousOn (thresholdAction s h) (Icc 0 1):=by
  obtain ⟨B,B0,H⟩:=slab_bdd (R:=0) (b:=1) C.continuousOn
  intro x X
  unfold thresholdAction
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>8*B)
  · filter_upwards [self_mem_nhdsWithin] with v V
    exact (threshold_driving_measurable s C V).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v V
    apply ae_of_all
    intro y Y
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at Y
    exact threshold_driving_cap S V (H y Y)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro y Y
    exact ((optical_threshold_radial_continuous s y).mul_const (h y)) x X

lemma threshold_action_hol {x B:ℝ} (X:x∈Icc 0 1) {Y:ℂ→ℝ→ℂ}
    (C:∀s∈openRight,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>Y s y) openRight)
    (H:∀s∈openRight,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    DifferentiableOn ℂ (fun s=>thresholdAction s (Y s) x) openRight:=by
  apply Jost.holomorphic_interval (show (0:ℝ)≤1 by norm_num) openRight_open (M:=8*B)
  · intro s S;exact threshold_driving_measurable s (C s S) X
  · intro y Y';exact (optical_threshold_hol x y X).fun_mul (D y Y')
  · intro s S y Y';exact threshold_driving_cap (open_closed S) X (H s S y Y')

lemma threshold_action_closed {x B:ℝ} (X:x∈Icc 0 1) {Y:ℂ→ℝ→ℂ}
    (C:∀s∈closedRight,Continuous (Y s))
    (D:∀y∈Ioc (0:ℝ) 1,ContinuousOn (fun s=>Y s y) closedRight)
    (H:∀s∈closedRight,∀y∈Ioc (0:ℝ) 1,‖Y s y‖≤B):
    ContinuousOn (fun s=>thresholdAction s (Y s) x) closedRight:=by
  intro v V
  unfold thresholdAction
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>8*B)
  · filter_upwards [self_mem_nhdsWithin] with s S
    exact (threshold_driving_measurable s (C s S) X).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s S
    apply ae_of_all
    intro y Y'
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at Y'
    exact threshold_driving_cap S X (H s S y Y')
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro y Y'
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at Y'
    exact ((optical_threshold_closed x y X).mul (D y Y')) v V

lemma threshold_action_linear_sub {s:ℂ} (S:s∈closedRight) {h j:ℝ→ℂ}
    (H:Continuous h) (J:Continuous j) {x:ℝ} (X:x∈Icc 0 1):
    thresholdAction s (h-j) x=thresholdAction s h x-thresholdAction s j x:=by
  unfold thresholdAction
  have E:thresholdDriving s (h-j) x=thresholdDriving s h x-thresholdDriving s j x:=by
    funext y;unfold thresholdDriving;simp only [Pi.sub_apply,mul_sub]
  rw [E]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (threshold_driving_integrable S H X (by norm_num) le_rfl le_rfl)
    (threshold_driving_integrable S J X (by norm_num) le_rfl le_rfl)]

lemma threshold_action_weighted_bound {s:ℂ} (S:s∈closedRight) {h:ℝ→ℂ} (C:Continuous h)
    {B rate x:ℝ} (B0:0≤B) (r0:0<rate) (X:x∈Icc 0 1)
    (H:∀y∈Ioc 0 1,‖h y‖≤B*weight rate 0 y):
    ‖thresholdAction s h x/(weight rate 0 x:ℂ)‖≤(8/rate)*B:=by
  rw [threshold_action_truncate S C X,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)]
  apply (div_le_iff₀ (weight_pos ..)).mpr
  have M:Continuous (fun y=>8*B*weight rate 0 y):=(weight_cont rate 0).const_mul _
  have I:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=thresholdDriving s h x)
    X.1 (ae_of_all _ (fun y Y=>(threshold_driving_cap S X (H y ⟨Y.1,Y.2.trans X.2⟩)).trans_eq (by ring)))
    (M.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_const_mul,weight_integral r0] at I
  exact I.trans (by
    have E:0≤8*B/rate:=by positivity
    have K:=mul_le_mul_of_nonneg_left (sub_le_self (weight rate 0 x) zero_le_one) E
    linarith only [K,show 8*B*((weight rate 0 x-1)/rate)=8*B/rate*(weight rate 0 x-1) by ring,
      show (8/rate)*B*weight rate 0 x=8*B/rate*weight rate 0 x by ring])

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
