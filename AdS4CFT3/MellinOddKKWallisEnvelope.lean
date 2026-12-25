import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-!
# A uniform half-shift envelope for separated spin and KK charge

The normalized odd-charge leading-twist Einstein OPE is a half-shifted
Pochhammer ratio. Pointwise Stirling asymptotics do not by themselves control
a second label going to infinity. The single-step Wallis factor is squeezed
between *telescoping* rational factors. The offsets 1/4 and 1/3 are chosen
from the exact residual polynomials, not by fitting charge or spin data.

Here `N` counts the number of half-shift factors and `j` is the actual spin.
All inequalities are finite-label statements; the bound in
`relative_error` is uniform in `N`, even if it grows much faster than `j`.
-/
namespace AdS4CFT3.MellinOddKKWallisEnvelope
open Filter
open scoped Topology
noncomputable section

/-- Positive one-step normalization at total angular index `x`. -/
def step (x : ℝ) : ℝ := (x + 1/2)/(x+1)

/-- The positive suppression relative to the signed threshold-independent
tensor normalization, before the physical identification with the OPE. -/
def amp (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => step ((j:ℝ)+n) * amp j n

/-- Telescoping comparator from a shifted linear factor. -/
def box (s : ℝ) (j n : ℕ) : ℝ := (j+s)/(j+n+s)

theorem step_pos {x : ℝ} (h : 0 ≤ x) : 0 < step x := by
  unfold step; positivity

theorem step_lt_one {x : ℝ} (h : 0 ≤ x) : step x < 1 := by
  unfold step
  apply (div_lt_one (by positivity)).2
  linarith

theorem amp_pos (j n : ℕ) : 0 < amp j n := by
  induction n with
  | zero => norm_num [amp]
  | succ n ih => exact mul_pos (step_pos (by positivity)) ih

theorem amp_le_one (j n : ℕ) : amp j n ≤ 1 := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    calc
      amp j (n+1) = step ((j:ℝ)+n) * amp j n := rfl
      _ ≤ 1 * amp j n := mul_le_mul_of_nonneg_right
          (step_lt_one (by positivity)).le (amp_pos ..).le
      _ ≤ 1 := by simpa using ih

/-- Increasing the external charge at fixed spin strictly suppresses
the normalized coefficient at each finite label. -/
theorem amp_step_strict (j n : ℕ) : amp j (n+1) < amp j n := by
  calc
    amp j (n+1) = step ((j:ℝ)+n) * amp j n := rfl
    _ < 1 * amp j n := mul_lt_mul_of_pos_right
          (step_lt_one (by positivity)) (amp_pos ..)
    _ = amp j n := one_mul _

theorem amp_antitone (j : ℕ) : StrictAnti (amp j) :=
  strictAnti_nat_of_succ_lt (amp_step_strict j)

/-- Exact positive lower residual for squared Wallis factors. -/
theorem lower_step {x : ℝ} (h : 0 ≤ x) :
    (x+1/4)/(x+1+1/4) < (step x)^2 := by
  unfold step
  have a : 0 < x+1 := by positivity
  have b : 0 < x+1+1/4 := by positivity
  rw [div_pow]
  apply (div_lt_div_iff₀ b (sq_pos_of_pos a)).2
  nlinarith

/-- The upper residual is proportional to the nonnegative running index. -/
theorem upper_step {x : ℝ} (h : 0 ≤ x) :
    (step x)^2 ≤ (x+1/3)/(x+1+1/3) := by
  unfold step
  have a : 0 < x+1 := by positivity
  have b : 0 < x+1+1/3 := by positivity
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos a) b).2
  nlinarith

theorem box_zero {s : ℝ} (hs : 0 < s) (j : ℕ) : box s j 0 = 1 := by
  simp [box, show (j:ℝ)+s ≠ 0 by positivity]

theorem box_pos {s : ℝ} (hs : 0 < s) (j n : ℕ) : 0 < box s j n := by
  unfold box; positivity

theorem box_succ {s : ℝ} (hs : 0 < s) (j n : ℕ) :
    box s j (n+1) = (((j:ℝ)+n+s)/(j+n+1+s)) * box s j n := by
  unfold box
  push_cast
  field_simp (disch := positivity)
  <;> ring

/-- All spins and all charge-separations simultaneously. -/
theorem envelope (j n : ℕ) :
    box (1/4) j n ≤ amp j n ^ 2 ∧ amp j n ^ 2 ≤ box (1/3) j n := by
  induction n with
  | zero => rw [box_zero (by norm_num), box_zero (by norm_num)]; norm_num [amp]
  | succ n ih =>
    simp only [amp,mul_pow]
    rw [box_succ (by norm_num : (0:ℝ)<1/4), box_succ (by norm_num : (0:ℝ)<1/3)]
    constructor
    · exact mul_le_mul (lower_step (by positivity)).le ih.1 (box_pos (by norm_num) ..).le (sq_nonneg _)
    · exact mul_le_mul (upper_step (by positivity)) ih.2 (sq_nonneg _) (by positivity)

/-- The square of the asymptotic suppression in the two independent labels. -/
def shape (j n : ℕ) : ℝ := j / ((j:ℝ)+n)

/-- Offset by a positive constant from the unshifted scaling prediction. -/
theorem box_sub {s : ℝ} (hs : 0 < s) {j : ℕ} (hj : 0 < j) (n : ℕ) :
    box s j n - shape j n =
      s*n / (((j:ℝ)+n)*((j:ℝ)+n+s)) := by
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold box shape; field_simp (disch := positivity) <;> ring

theorem shape_pos {j : ℕ} (hj : 0 < j) (n : ℕ) : 0 < shape j n := by
  have : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold shape; positivity

/-- Explicit finite-label error bound. The dependence on `n` is retained
so the error is identically zero at the empty charge separation. -/
theorem relative_error {j : ℕ} (hj : 0 < j) (n : ℕ) :
    0 ≤ amp j n ^ 2 / shape j n - 1 ∧
    amp j n ^ 2 / shape j n - 1 ≤
      (n:ℝ) / (3*j*((j:ℝ)+n+1/3)) := by
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have h := envelope j n
  have s := shape_pos hj n
  have lo : 0 ≤ box (1/4) j n - shape j n := by
    rw [box_sub (by norm_num) hj n]; positivity
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ s).2
    linarith [h.1]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ s).2
    apply h.2.trans
    unfold shape box
    field_simp (disch := positivity)
    <;> nlinarith

/-- Crucially, the relative estimate does not deteriorate for large charge. -/
theorem uniform_error {j : ℕ} (hj : 0 < j) (n : ℕ) :
    0 ≤ amp j n ^ 2 / shape j n - 1 ∧
    amp j n ^ 2 / shape j n - 1 ≤ 1 / (3*(j:ℝ)) := by
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  refine ⟨(relative_error hj n).1, (relative_error hj n).2.trans ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- Absolute error is bounded even if the limiting suppression is zero. -/
theorem absolute_error {j : ℕ} (hj : 0 < j) (n : ℕ) :
    0 ≤ amp j n ^ 2 - shape j n ∧ amp j n ^ 2 - shape j n ≤ 1/(3*(j:ℝ)) := by
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  have es := uniform_error hj n
  have s := shape_pos hj n
  have u : shape j n ≤ 1 := by unfold shape; apply (div_le_one (by positivity)).2; exact le_add_of_nonneg_right (by positivity)
  have lo := (le_div_iff₀ s).mp ((sub_nonneg.mp es.1))
  have hi := (div_le_iff₀ s).mp (sub_le_iff_le_add.mp es.2)
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1/(3*(j:ℝ)))]

/-- A double-scaling asymptotic uniform in any sequence of external charges.
No regularity or monotonicity of `n` is required. -/
theorem uniform_limit {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (n : ℕ → ℕ) :
    Tendsto (fun k => amp (j k) (n k)^2 / shape (j k) (n k)) atTop (𝓝 1) := by
  have jlim : Tendsto (fun k => (j k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have den : Tendsto (fun k => 3*(j k:ℝ)) atTop atTop :=
    jlim.const_mul_atTop (by norm_num)
  have hi : Tendsto (fun k => 1/(3*(j k:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop den
  have E : ∀ᶠ k : ℕ in atTop, 0 ≤ amp (j k) (n k)^2 / shape (j k) (n k) - 1 ∧
          amp (j k) (n k)^2 / shape (j k) (n k) - 1 ≤ 1/(3*(j k:ℝ)) := by
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
    exact uniform_error hk _
  have z : Tendsto (fun k => amp (j k) (n k)^2 / shape (j k) (n k) - 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
       (E.mono fun _ h => h.1) (E.mono fun _ h => h.2)
  simpa only [sub_add_cancel,zero_add] using z.add (tendsto_const_nhds (x:=(1:ℝ)))

end
end AdS4CFT3.MellinOddKKWallisEnvelope
