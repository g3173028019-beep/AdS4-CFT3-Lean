import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStrip
/-!
The same actual horizon sums and radial derivatives now converge
uniformly at arbitrarily large Fourier frequencies. Prove joint
frequency holomorphy on the strict half-strip without cutting off
its imaginary direction.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

theorem incoming_weighted_bound {a K c : ℝ} (hot : a < 3) {s x H w : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) (j n : ℕ)
    (W : ‖w‖ ≤ 2*(4:ℝ)^n) :
    ‖w*frobCoeff a K c s H (n+j)*x^n‖ ≤ frobSeriesMajorant a K c H j n := by
  let R := frobGrowth a K c
  have R0 : 0 < R := frobGrowth_pos hot K c
  have A := incoming_coefficient_bound (K:=K) (c:=c) hot S H (n+j)
  have B : 4*R*‖x‖ ≤ 1/2 := by
    calc
      _ ≤ 4*R*frobRadius a K c := mul_le_mul_of_nonneg_left X (by positivity)
      _ = 1/2 := frobRadius_mul_growth hot K c
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (2*(4:ℝ)^n)*(‖H‖*R^(n+j))*‖x‖^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul W A (norm_nonneg _) (by positivity)) (by positivity)
    _ = 2*‖H‖*R^j*(4*R*‖x‖)^n := by rw [pow_add,mul_pow,mul_pow]; ring
    _ ≤ frobSeriesMajorant a K c H j n := by
      unfold frobSeriesMajorant
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) B _) (by positivity)

lemma incoming_term_bound {a K c : ℝ} (hot : a < 3) {s x H : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) (n : ℕ) :
    ‖frobTerm a K c s H x n‖ ≤ frobSeriesMajorant a K c H 0 n := by
  have W : ‖(1:ℂ)‖ ≤ 2*(4:ℝ)^n := by
    rw [norm_one]
    linarith [one_le_pow₀ (a:=(4:ℝ)) (n:=n) (by norm_num)]
  simpa only [frobTerm,Nat.add_zero,one_mul] using incoming_weighted_bound hot S X 0 n W

lemma incoming_first_bound {a K c : ℝ} (hot : a < 3) {s x H : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) (n : ℕ) :
    ‖frobFirstTerm a K c s H x n‖ ≤ frobSeriesMajorant a K c H 1 n :=
  incoming_weighted_bound hot S X 1 n (frob_weight_one_bound n)

lemma incoming_second_bound {a K c : ℝ} (hot : a < 3) {s x H : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) (n : ℕ) :
    ‖frobSecondTerm a K c s H x n‖ ≤ frobSeriesMajorant a K c H 2 n :=
  incoming_weighted_bound hot S X 2 n (frob_weight_two_bound n)

theorem incoming_series_summable {a K c : ℝ} (hot : a < 3) {s x H : ℂ}
    (S : s ∈ incomingHalfStrip a) (X : ‖x‖ ≤ frobRadius a K c) :
    Summable (frobTerm a K c s H x) ∧ Summable (frobFirstTerm a K c s H x) ∧
      Summable (frobSecondTerm a K c s H x) :=
  ⟨Summable.of_norm_bounded (frob_majorant_summable a K c H 0) (incoming_term_bound hot S X),
    Summable.of_norm_bounded (frob_majorant_summable a K c H 1) (incoming_first_bound hot S X),
    Summable.of_norm_bounded (frob_majorant_summable a K c H 2) (incoming_second_bound hot S X)⟩

lemma incoming_open_mem {a : ℝ} {s : ℂ} (S : s ∈ incomingOpenHalfStrip a) :
    s ∈ incomingHalfStrip a := by
  change -hotKappa a/4 ≤ s.re
  exact le_of_lt (show -hotKappa a/4 < s.re from S)

theorem incoming_state_holomorphic {a K c : ℝ} (hot : a < 3) (H : ℂ) :
    ∀ n : ℕ,
      DifferentiableOn ℂ (fun s => (frobState a K c s H n).1) (incomingOpenHalfStrip a) ∧
      DifferentiableOn ℂ (fun s => (frobState a K c s H n).2.1) (incomingOpenHalfStrip a) ∧
      DifferentiableOn ℂ (fun s => (frobState a K c s H n).2.2) (incomingOpenHalfStrip a) := by
  intro n
  induction n with
  | zero => exact ⟨differentiableOn_const _,differentiableOn_const _,differentiableOn_const _⟩
  | succ n ih =>
    obtain ⟨A,B,C⟩ := ih
    exact ⟨(((A.const_mul _).add (B.const_mul _)).add (C.const_mul _)).div
      (frobDen_holomorphic a (n+1)).differentiableOn
      (fun s S => incoming_denominator_ne hot (incoming_open_mem S) (Nat.succ_pos n)), A,B⟩

lemma incoming_coeff_holomorphic {a K c : ℝ} (hot : a < 3) (H : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (fun s => frobCoeff a K c s H n) (incomingOpenHalfStrip a) :=
  (incoming_state_holomorphic hot H n).1

theorem incoming_field_holomorphic {a K c : ℝ} (hot : a < 3) {H x : ℂ}
    (X : ‖x‖ ≤ frobRadius a K c) :
    DifferentiableOn ℂ (fun s => frobField a K c s H x) (incomingOpenHalfStrip a) := by
  unfold frobField
  exact Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 0)
    (fun n => (incoming_coeff_holomorphic hot H n).mul_const (x^n))
    (incomingOpenHalfStrip_open a) (fun n s S => incoming_term_bound hot (incoming_open_mem S) X n)

theorem incoming_first_holomorphic {a K c : ℝ} (hot : a < 3) {H x : ℂ}
    (X : ‖x‖ ≤ frobRadius a K c) :
    DifferentiableOn ℂ (fun s => frobFirst a K c s H x) (incomingOpenHalfStrip a) := by
  unfold frobFirst
  exact Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 1)
    (fun n => ((incoming_coeff_holomorphic hot H (n+1)).const_mul ((n+1:ℕ):ℂ)).mul_const (x^n))
    (incomingOpenHalfStrip_open a) (fun n s S => incoming_first_bound hot (incoming_open_mem S) X n)

theorem incoming_second_holomorphic {a K c : ℝ} (hot : a < 3) {H x : ℂ}
    (X : ‖x‖ ≤ frobRadius a K c) :
    DifferentiableOn ℂ (fun s => frobSecond a K c s H x) (incomingOpenHalfStrip a) := by
  unfold frobSecond
  exact Complex.differentiableOn_tsum_of_summable_norm (frob_majorant_summable a K c H 2)
    (fun n => ((incoming_coeff_holomorphic hot H (n+2)).const_mul
      (((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ))).mul_const (x^n))
    (incomingOpenHalfStrip_open a) (fun n s S => incoming_second_bound hot (incoming_open_mem S) X n)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
