import AdS4CFT3.MellinOddKKWallisEnvelope
import Mathlib.Analysis.Real.Sqrt
/-!
# The joint spin-charge profile and noncommuting iterated limits

This file turns the finite Wallis envelope into an actual scaling function.
One cannot first replace the finite-charge coefficients by their high-spin
values and then infer a high-charge angular distribution. Even the pointwise
iterated normalized limits differ. In the diagonal regime `n/j → t`, the
positive amplitude is `1/sqrt(1+t)`. No fixed ratio is needed for the
finite-error estimate from the companion module.
-/
namespace AdS4CFT3.MellinOddKKSpinChargeLimits
open Filter Real
open MellinOddKKWallisEnvelope
open scoped Topology
noncomputable section

theorem shape_as_ratio {j : ℕ} (hj : 0 < j) (n : ℕ) :
    shape j n = 1/(1+(n:ℝ)/j) := by
  have jpos : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold shape
  field_simp (disch:=positivity)
  <;> ring

theorem shape_at_ratio {j n : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun k => (n k:ℝ)/(j k:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k => shape (j k) (n k)) atTop (𝓝 (1/(1+t))) := by
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add h) (by positivity : (1:ℝ)+t≠0)
  apply lim.congr'
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
  exact (shape_as_ratio hk _).symm

/-- All paths with finite nonnegative charge-to-spin ratio. -/
theorem squared_at_ratio {j n : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun k => (n k:ℝ)/(j k:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k => amp (j k) (n k)^2) atTop (𝓝 (1/(1+t))) := by
  have v := (uniform_limit hj n).mul (shape_at_ratio ht hj h)
  rw [one_mul] at v
  apply v.congr'
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_cancel₀ _ (shape_pos hk _).ne'

theorem amp_at_ratio {j n : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun k => (n k:ℝ)/(j k:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k => amp (j k) (n k)) atTop (𝓝 (sqrt (1/(1+t)))) := by
  simpa only [Function.comp_def, sqrt_sq (amp_pos _ _).le] using
    (continuous_sqrt.continuousAt.tendsto.comp (squared_at_ratio ht hj h))

/-- For fixed separation, the positive amplitude tends to one. -/
theorem spin_first (n : ℕ) : Tendsto (fun j => amp j n) atTop (𝓝 1) := by
  have r : Tendsto (fun j : ℕ => (n:ℝ)/j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (amp_at_ratio (j:=id) (n:=fun _=>n) (t:=0) le_rfl tendsto_id r)

/-- A complementary large-charge bound works even at zero spin.
The normalization decreases to zero before the spin limit is taken. -/
theorem charge_first_sq (j : ℕ) : Tendsto (fun n => amp j n ^ 2) atTop (𝓝 0) := by
  have d : Tendsto (fun n : ℕ => (j:ℝ) + n + 1/3) atTop atTop := by
    have dk : Tendsto (fun n : ℕ => (n:ℝ) + ((j:ℝ)+1/3)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(j:ℝ)+1/3))
    apply dk.congr; intro n; ring
  have boxlim : Tendsto (box (1/3) j) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(j:ℝ)+1/3)).div_atTop d
  exact squeeze_zero (fun _ => sq_nonneg _) (fun n => (envelope j n).2) boxlim

theorem charge_first (j : ℕ) : Tendsto (amp j) atTop (𝓝 0) := by
  simpa only [Function.comp_def,sqrt_zero,sqrt_sq (amp_pos _ _).le] using
    (continuous_sqrt.continuousAt.tendsto.comp (charge_first_sq j))

/-- A power-law crossover is not obtained by commuting the two single-label
limits. This is a statement about the normalized leading-twist tensor weight,
not about exchanging limits of the full crossing sum. -/
theorem two_orders :
    (∀ n : ℕ, Tendsto (fun j => amp j n) atTop (𝓝 1)) ∧
    (∀ j : ℕ, Tendsto (fun n => amp j n) atTop (𝓝 0)) ∧ ((1:ℝ)≠0) :=
  ⟨spin_first, charge_first, one_ne_zero⟩

/-- The joint high-charge/high-spin limit when the spin fraction vanishes:
no assumption that `j` tends to infinity is needed. -/
theorem charge_dominates {j n : ℕ → ℕ}
    (h : Tendsto (fun k => box (1/3) (j k) (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => amp (j k) (n k)) atTop (𝓝 0) := by
  have v : Tendsto (fun k => amp (j k) (n k)^2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _) (fun k => (envelope (j k) (n k)).2) h
  simpa only [Function.comp_def,sqrt_zero,sqrt_sq (amp_pos _ _).le] using
    (continuous_sqrt.continuousAt.tendsto.comp v)

end
end AdS4CFT3.MellinOddKKSpinChargeLimits
