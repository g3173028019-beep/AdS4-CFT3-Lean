import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdFixedPoint
/-!
# Uniform true threshold solution and complex frequency regularity

The exact global partner field is the limit of ordinary
physical Picard iterates with one fixed geometric error
bound on the full closed causal half-plane. Its radial
values are therefore holomorphic in the interior and
relatively continuous everywhere, including the zero
frequency of the actual extremal throat.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal
open AdS4CFT3.Scalar.Thermal Jost

def thresholdIterations (H:ℂ):ℕ→ℂ→ℝ→ℂ
  | 0=>fun _ _=>0
  | n+1=>fun s x=>H+thresholdAction s (thresholdIterations H n s) (projIcc 0 1 threshWidth x)

def thresholdAmplitudeCap (H:ℂ):ℝ:=2*‖H‖*weight thresholdRate 0 1

lemma threshold_iteration_step (H s:ℂ) (n:ℕ) {x:ℝ} (X:x∈Icc 0 1):
    thresholdIterations H (n+1) s x=H+thresholdAction s (thresholdIterations H n s) x:=by
  simp only [thresholdIterations,projIcc_of_mem threshWidth X]

lemma threshold_iteration_continuous (H:ℂ) {s:ℂ} (S:s∈closedRight) (n:ℕ):
    Continuous (thresholdIterations H n s):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>
    exact continuous_const.add ((threshold_action_radial_continuous S ih).restrict.comp continuous_projIcc)

lemma threshold_weight_le {x:ℝ} (X:x≤1):
    weight thresholdRate 0 x≤weight thresholdRate 0 1:=by
  unfold weight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right X _) (by norm_num [thresholdRate]))

theorem threshold_picard_error (H:ℂ) {s:ℂ} (S:s∈closedRight) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,‖thresholdIterations H n s x-thresholdSelected H s x‖≤
      ((1/2:ℝ)^n*(2*‖H‖))*weight thresholdRate 0 x:=by
  let Q:=threshold_selected_spec H S
  induction n with
  | zero=>
    intro x X
    simpa only [thresholdIterations,zero_sub,norm_neg,pow_zero,one_mul] using threshold_solution_cap S Q x X
  | succ n ih=>
    intro x X
    let B:ℝ:=(1/2:ℝ)^n*(2*‖H‖)
    have B0:0≤B:=by unfold B;positivity
    have W:=threshold_action_weighted_bound S ((threshold_iteration_continuous H S n).sub Q.continuous)
      B0 (by norm_num [thresholdRate]:0<thresholdRate) X (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ..)] at W
    have E:‖thresholdAction s (thresholdIterations H n s-thresholdSelected H s) x‖≤
        (1/2:ℝ)*B*weight thresholdRate 0 x:=by
      have A:‖thresholdAction s (thresholdIterations H n s-thresholdSelected H s) x‖≤
          (8/thresholdRate)*B*weight thresholdRate 0 x:=(div_le_iff₀ (weight_pos ..)).mp W
      norm_num [thresholdRate] at A ⊢
      exact A
    rw [threshold_iteration_step H s n X,Q.equation x X,add_sub_add_left_eq_sub,
      ←threshold_action_linear_sub S (threshold_iteration_continuous H S n) Q.continuous X]
    apply E.trans_eq
    unfold B
    rw [pow_succ]
    ring

lemma threshold_picard_cap (H:ℂ) {s:ℂ} (S:s∈closedRight) (n:ℕ) {x:ℝ} (X:x∈Icc 0 1):
    ‖thresholdIterations H n s x‖≤2*thresholdAmplitudeCap H:=by
  have P:=threshold_picard_error H S n x X
  have Q:=threshold_solution_cap S (threshold_selected_spec H S) x X
  have B:=norm_le_norm_sub_add (thresholdIterations H n s x) (thresholdSelected H s x)
  have Z:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have H0:0≤2*‖H‖:=by positivity
  have R:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Z H0) (weight_pos thresholdRate 0 x).le
  have W:=mul_le_mul_of_nonneg_left (threshold_weight_le X.2) H0
  unfold thresholdAmplitudeCap
  nlinarith only [P,Q,B,R,W]

theorem threshold_selected_uniform (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    TendstoUniformlyOn (fun n s=>thresholdIterations H n s x) (fun s=>thresholdSelected H s x) atTop closedRight:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ep
  have T:=((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_const
    (2*‖H‖)).mul_const (weight thresholdRate 0 x)
  simp only [zero_mul] at T
  filter_upwards [T.eventually (Iio_mem_nhds ep)] with n bound
  intro s S
  rw [dist_comm,dist_eq_norm]
  exact (threshold_picard_error H S n x X).trans_lt bound

theorem threshold_iterator_hol (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,DifferentiableOn ℂ (fun s=>thresholdIterations H n s x) openRight:=by
  induction n with
  | zero=>intro x X;exact differentiableOn_const _
  | succ n ih=>
    intro x X
    simp only [thresholdIterations,projIcc_of_mem threshWidth X]
    apply DifferentiableOn.const_add
    exact threshold_action_hol (B:=2*thresholdAmplitudeCap H) X
      (fun s S=>threshold_iteration_continuous H (open_closed S) n) (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
      (fun s S y Y=>threshold_picard_cap H (open_closed S) n ⟨Y.1.le,Y.2⟩)

theorem threshold_iterator_closed (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,ContinuousOn (fun s=>thresholdIterations H n s x) closedRight:=by
  induction n with
  | zero=>intro x X;exact continuousOn_const
  | succ n ih=>
    intro x X
    simp only [thresholdIterations,projIcc_of_mem threshWidth X]
    apply ContinuousOn.add continuousOn_const
    exact threshold_action_closed (B:=2*thresholdAmplitudeCap H) X
      (fun s S=>threshold_iteration_continuous H S n) (fun y Y=>ih y ⟨Y.1.le,Y.2⟩)
      (fun s S y Y=>threshold_picard_cap H S n ⟨Y.1.le,Y.2⟩)

theorem threshold_selected_hol (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    DifferentiableOn ℂ (fun s=>thresholdSelected H s x) openRight:=
  ((threshold_selected_uniform H X).mono open_closed).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n=>threshold_iterator_hol H n x X)) openRight_open

theorem threshold_selected_closed (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (fun s=>thresholdSelected H s x) closedRight:=
  (threshold_selected_uniform H X).tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall (fun n=>threshold_iterator_closed H n x X)).frequently

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
