import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSeriesDeriv
/-!
# Uniform incoming Frobenius series on the complete nonresonant half-strip

The true horizon recurrence has frequency dependence *only* in its
denominator. Thus the former absolute-frequency cutoff is unnecessary:
for Re s ≥ −κ/4 the same radius works at every imaginary frequency.
This is an actual uniform estimate on an unbounded complex half-plane,
not an assumed analytic continuation of its summed response.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set Metric
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def incomingHalfStrip (a : ℝ) : Set ℂ := {s | -(hotKappa a)/4 ≤ s.re}
def incomingOpenHalfStrip (a : ℝ) : Set ℂ := {s | -(hotKappa a)/4 < s.re}

lemma incomingOpenHalfStrip_open (a : ℝ) : IsOpen (incomingOpenHalfStrip a) :=
  isOpen_lt continuous_const Complex.continuous_re

lemma incoming_disk_subset_halfstrip (a : ℝ) : frobDisk a ⊆ incomingHalfStrip a := by
  intro s S
  have H := Complex.abs_re_le_norm s
  have B : ‖s‖ ≤ hotKappa a/4 := S
  change -hotKappa a/4 ≤ s.re
  linarith [neg_abs_le s.re]

theorem incoming_denominator_bound {a : ℝ} (hot : a < 3) {s : ℂ}
    (S : s ∈ incomingHalfStrip a) {n : ℕ} (N : 0 < n) :
    hotKappa a*(n:ℝ)^2/2 ≤ ‖frobDen a s n‖ := by
  have kp := frob_kappa_pos hot
  have nr : 0 < (n:ℝ) := by exact_mod_cast N
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast N
  have B : -hotKappa a/4 ≤ s.re := S
  have E : ((hotKappa a:ℂ)*(n:ℂ)+2*s).re = hotKappa a*(n:ℝ)+2*s.re := by
    simp [Complex.add_re,Complex.mul_re]
  have L := Complex.re_le_norm ((hotKappa a:ℂ)*(n:ℂ)+2*s)
  rw [E] at L
  have J : hotKappa a*(n:ℝ)/2 ≤ ‖(hotKappa a:ℂ)*(n:ℂ)+2*s‖ := by
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr n1)]
  unfold frobDen
  rw [norm_mul,Complex.norm_natCast]
  nlinarith [mul_le_mul_of_nonneg_left J nr.le]

lemma incoming_denominator_ne {a : ℝ} (hot : a < 3) {s : ℂ}
    (S : s ∈ incomingHalfStrip a) {n : ℕ} (N : 0 < n) :
    frobDen a s n ≠ 0 := by
  have kp := frob_kappa_pos hot
  have nr : 0 < (n:ℝ) := by exact_mod_cast N
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (incoming_denominator_bound hot S N))

/-- Uniform one-step contraction into the same geometric cone, even
when Im s is unbounded. No frequency-dependent radius is introduced. -/
lemma incoming_next_bound {a K c : ℝ} (hot : a < 3) {s : ℂ}
    (S : s ∈ incomingHalfStrip a) {n : ℕ} (N : 0 < n) {X Y Z : ℂ} {T : ℝ}
    (T0 : 0 ≤ T) (A : ‖X‖ ≤ T) (B : ‖Y‖ ≤ T) (C : ‖Z‖ ≤ T) :
    ‖(frobA a K c n*X+frobB a c n*Y+frobC a n*Z)/frobDen a s n‖ ≤
      frobGrowth a K c*T := by
  have Q1 := frobQ₁_nonneg a K c
  have Q2 := frobQ₂_nonneg a c
  have Q3 := frobQ₃_nonneg a
  have kp := frob_kappa_pos hot
  have nr : 0 < (n:ℝ) := by exact_mod_cast N
  have h1 : ‖frobA a K c n*X‖ ≤ frobQ₁ a K c*(n:ℝ)^2*T := by
    rw [norm_mul]
    exact mul_le_mul (frobA_norm_bound a K c N) A (norm_nonneg _) (by positivity)
  have h2 : ‖frobB a c n*Y‖ ≤ frobQ₂ a c*(n:ℝ)^2*T := by
    rw [norm_mul]
    exact mul_le_mul (frobB_norm_bound a c N) B (norm_nonneg _) (by positivity)
  have h3 : ‖frobC a n*Z‖ ≤ frobQ₃ a*(n:ℝ)^2*T := by
    rw [norm_mul]
    exact mul_le_mul (frobC_norm_bound a N) C (norm_nonneg _) (by positivity)
  have H := (norm_add_le (frobA a K c n*X+frobB a c n*Y) (frobC a n*Z)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  let q := frobQ₁ a K c+frobQ₂ a c+frobQ₃ a
  have q0 : 0 ≤ q := by unfold q; positivity
  have U : ‖frobA a K c n*X+frobB a c n*Y+frobC a n*Z‖ ≤ q*(n:ℝ)^2*T := by
    convert H using 1 <;> unfold q <;> ring
  rw [norm_div]
  calc
    _ ≤ q*(n:ℝ)^2*T/‖frobDen a s n‖ :=
      div_le_div_of_nonneg_right U (norm_nonneg _)
    _ ≤ q*(n:ℝ)^2*T/(hotKappa a*(n:ℝ)^2/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (incoming_denominator_bound hot S N)
    _ = (2*q/hotKappa a)*T := by field_simp [kp.ne',nr.ne'] <;> ring
    _ ≤ frobGrowth a K c*T := by
      apply mul_le_mul_of_nonneg_right _ T0
      unfold frobGrowth q
      linarith

theorem incoming_geometric_majorant {a K c : ℝ} (hot : a < 3) {s : ℂ}
    (S : s ∈ incomingHalfStrip a) (H : ℂ) :
    ∀ n : ℕ, ‖(frobState a K c s H n).1‖ ≤ ‖H‖*frobGrowth a K c^n ∧
      ‖(frobState a K c s H n).2.1‖ ≤ ‖H‖*frobGrowth a K c^n ∧
      ‖(frobState a K c s H n).2.2‖ ≤ ‖H‖*frobGrowth a K c^n := by
  have G := frobGrowth_ge_one hot K c
  have gp := frobGrowth_pos hot K c
  intro n
  induction n with
  | zero => simp [frobState]
  | succ n ih =>
    obtain ⟨A,B,C⟩ := ih
    let T := ‖H‖*frobGrowth a K c^n
    have T0 : 0 ≤ T := by unfold T; positivity
    have NX := incoming_next_bound (K:=K) (c:=c) hot S (Nat.succ_pos n) T0 A B C
    have E : frobGrowth a K c*T = ‖H‖*frobGrowth a K c^(n+1) := by unfold T; rw [pow_succ]; ring
    have U : T ≤ ‖H‖*frobGrowth a K c^(n+1) := by
      rw [←E]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right G T0
    refine ⟨?_,A.trans U,B.trans U⟩
    rw [←E]
    exact NX

theorem incoming_coefficient_bound {a K c : ℝ} (hot : a < 3) {s : ℂ}
    (S : s ∈ incomingHalfStrip a) (H : ℂ) (n : ℕ) :
    ‖frobCoeff a K c s H n‖ ≤ ‖H‖*frobGrowth a K c^n :=
  (incoming_geometric_majorant hot S H n).1

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
