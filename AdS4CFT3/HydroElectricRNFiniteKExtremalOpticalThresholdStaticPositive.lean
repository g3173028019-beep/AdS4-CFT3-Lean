import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdUV
/-!
# Nonzero actual transformed optical UV source at zero frequency

At s=0 the regularized partner kernel is nonnegative real.
Its genuine uniform Picard solution with H=1 has real part
at least one. The true boundary slope integral has
nonnegative real part. Thus Z(1)+Z′(1) cannot vanish,
which pins the Darboux-transformed zero-frequency Green
value exactly, not just along a positive real ray.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open AdS4CFT3.Scalar.Thermal Jost

lemma optical_threshold_static_positive {x:ℝ} (X:x∈Icc 0 1) (y:ℝ):
    ∃v:ℝ,0≤v∧opticalThresholdKernel 0 x y=(v:ℂ):=by
  by_cases Y:y∈Ioc (0:ℝ) 1
  · obtain ⟨A,B⟩:=optical_gap_bound X Y
    obtain ⟨E,H⟩:=optical_partner_nonnegative ⟨Y.1.le,Y.2⟩
    refine ⟨opticalGap x y*(2*y*(4-3*y)),mul_nonneg A H,?_⟩
    simp only [opticalThresholdKernel,if_pos Y,threshold_kernel_zero_frequency,E,ofReal_mul]
  · exact ⟨0,le_rfl,by simp [opticalThresholdKernel,Y]⟩

lemma complex_interval_re_nonnegative {f:ℝ→ℂ}
    (I:IntervalIntegrable f volume 0 1) (N:∀x∈Ioc (0:ℝ) 1,0≤(f x).re):
    0≤(∫ x in (0:ℝ)..1,f x).re:=by
  have J:IntegrableOn f (Ioc (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:(0:ℝ)≤1)).mp I
  have E:(∫ x in Ioc (0:ℝ) 1,(f x).re)=(∫ x in Ioc (0:ℝ) 1,f x).re:=
    integral_re (𝕜:=ℂ) J
  rw [intervalIntegral.integral_of_le (by norm_num),←E]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x X
  exact N x X

lemma threshold_static_action_nonnegative {h:ℝ→ℂ} (C:Continuous h) {x:ℝ} (X:x∈Icc 0 1)
    (H:∀y∈Icc (0:ℝ) 1,0≤(h y).re):
    0≤(thresholdAction 0 h x).re:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have I:=threshold_driving_integrable S C X (show (0:ℝ)≤1 by norm_num) le_rfl le_rfl
  unfold thresholdAction
  apply complex_interval_re_nonnegative I
  intro y Y
  obtain ⟨v,P,E⟩:=optical_threshold_static_positive X y
  unfold thresholdDriving
  rw [E]
  simp only [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,Pi.zero_apply]
  exact mul_nonneg P (H y ⟨Y.1.le,Y.2⟩)

lemma threshold_static_iter_nonnegative (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,0≤(thresholdIterations 1 n 0 x).re:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  induction n with
  | zero=>intro x X;simp [thresholdIterations]
  | succ n ih=>
    intro x X
    rw [threshold_iteration_step 1 0 n X,Complex.add_re,Complex.one_re]
    exact add_nonneg zero_le_one (threshold_static_action_nonnegative (threshold_iteration_continuous 1 S n) X ih)

theorem threshold_static_solution_nonnegative {x:ℝ} (X:x∈Icc 0 1):
    0≤(thresholdSelected 1 0 x).re:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have T:Filter.Tendsto (fun n=>thresholdIterations 1 n 0 x) atTop (𝓝 (thresholdSelected 1 0 x)):=
    (threshold_selected_uniform 1 X).tendsto_at S
  have R:Tendsto (fun n=>(thresholdIterations 1 n 0 x).re) atTop (𝓝 (thresholdSelected 1 0 x).re):=
    (Complex.continuous_re.tendsto _).comp T
  exact ge_of_tendsto R (Eventually.of_forall (fun n=>threshold_static_iter_nonnegative n x X))

theorem threshold_static_solution_ge_one {x:ℝ} (X:x∈Icc 0 1):
    1≤(thresholdSelected 1 0 x).re:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have A:=threshold_selected_spec 1 S
  rw [A.equation x X,Complex.add_re,Complex.one_re]
  exact le_add_of_nonneg_right (threshold_static_action_nonnegative A.continuous X (fun y Y=>threshold_static_solution_nonnegative Y))

lemma threshold_static_UV_slope_nonnegative:0≤(thresholdUVSlope 1 0).re:=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  let P:=optical_partner_patch S
  have C:Continuous (thresholdSelected 1 0):=(threshold_selected_spec 1 S).continuous
  have B0:0≤thresholdAmplitudeCap 1:=by unfold thresholdAmplitudeCap;positivity [weight_pos thresholdRate 0 1]
  have I:=P.driving_int C.continuousOn B0 (fun x X=>threshold_selected_cap_uniform 1 S ⟨X.1.le,X.2⟩) 0 1
  rw [threshold_slope_is_true_integral]
  unfold Jost.inner
  apply complex_interval_re_nonnegative I
  intro y Y
  obtain ⟨F,G⟩:=optical_partner_nonnegative ⟨Y.1.le,Y.2⟩
  simp only [driving,trim,if_pos Y,w,phase,mul_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul,F,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg G (threshold_static_solution_nonnegative ⟨Y.1.le,Y.2⟩)

theorem threshold_static_UV_sum_nonzero:
    thresholdUVField 1 0+thresholdUVSlope 1 0≠0:=by
  have A:1≤(thresholdUVField 1 0).re:=threshold_static_solution_ge_one (by norm_num)
  have B:=threshold_static_UV_slope_nonnegative
  intro E
  have D:=congrArg Complex.re E
  rw [Complex.add_re,Complex.zero_re] at D
  linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
