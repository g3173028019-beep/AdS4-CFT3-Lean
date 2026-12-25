import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Resolving and integrating the thermal scaling lines

This module integrates the *limiting line shape*, not a sequence of
black-brane spectral functions. It therefore needs no UV falloff or
uniform domination in momentum. `amplitude` denotes the integrated mass
divided by π, not the peak height. The latter is amplitude / width.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral

/-- Fixed-detuning Lorentzian with separately measurable mass and width. -/
def line (amplitude width detuning : ℝ) : ℝ :=
  amplitude * width / (width ^ 2 + detuning ^ 2)

private theorem denom_pos {w : ℝ} (hw : 0 < w) (u : ℝ) :
    0 < w ^ 2 + u ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg _)

/-- Normalisation for importing Mathlib's full Cauchy integral. -/
theorem line_dimensionless (A : ℝ) {w : ℝ} (hw : 0 < w) (u : ℝ) :
    line A w u = (A / w) * (1 + (w⁻¹ * u) ^ 2)⁻¹ := by
  unfold line
  have D := (denom_pos hw u).ne'
  have F : 1 + (w⁻¹ * u) ^ 2 ≠ 0 := by positivity
  field_simp [hw.ne', D, F] <;> ring

theorem line_integrable (A : ℝ) {w : ℝ} (hw : 0 < w) :
    Integrable (line A w) := by
  have eq : line A w = fun u => (A / w) * (1 + (w⁻¹ * u) ^ 2)⁻¹ :=
    funext (line_dimensionless A hw)
  rw [eq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hw.ne')).const_mul _

theorem line_mass (A : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ u : ℝ, line A w u) = π * A := by
  simp_rw [line_dimensionless A hw]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hw)]
  field_simp <;> ring

/-- A finite experimental detuning window captures an exact arctangent
fraction even when the width and weight are very different on two peaks. -/
theorem line_window (A : ℝ) {w : ℝ} (hw : 0 < w) (L U : ℝ) :
    (∫ u in L..U, line A w u) = A * (arctan (U / w) - arctan (L / w)) := by
  have e : line A w = fun u => (A * w) * (w^2 + u^2)⁻¹ :=
    funext (fun _ => by simp [line, div_eq_mul_inv])
  rw [e, intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hw.ne']
  field_simp <;> ring

theorem line_central_window (A : ℝ) {w : ℝ} (hw : 0 < w) (n : ℝ) :
    (∫ u in -(n*w)..n*w, line A w u) = 2 * A * arctan n := by
  rw [line_window A hw, mul_div_cancel_right₀ _ hw.ne', neg_div,
    mul_div_cancel_right₀ _ hw.ne', Real.arctan_neg]
  ring

theorem half_mass_within_one_width (A : ℝ) {w : ℝ} (hw : 0 < w) :
    (∫ u in -w..w, line A w u) = (∫ u : ℝ, line A w u) / 2 := by
  have e := line_central_window A hw 1
  rw [one_mul, Real.arctan_one] at e
  rw [line_mass A hw, e]
  ring

theorem line_half_max_iff {A w : ℝ} (hA : 0 < A) (hw : 0 < w) (u : ℝ) :
    line A w (0 : ℝ) / 2 ≤ line A w u ↔ |u| ≤ w := by
  have z : line A w 0 / 2 = A/(2*w) := by
    unfold line
    simp only [zero_pow (by decide : 2≠0), add_zero]
    field_simp [hw.ne'] <;> ring
  rw [z]
  unfold line
  rw [div_le_div_iff₀ (by positivity) (denom_pos hw u)]
  constructor
  · intro h
    have hsq : u^2 ≤ w^2 := by
      by_contra! hs
      nlinarith [mul_pos hA (sub_pos.mpr hs)]
    simpa only [abs_of_pos hw] using sq_le_sq.mp hsq
  · intro h
    have hsq : u^2 ≤ w^2 := sq_le_sq.mpr (by rwa [abs_of_pos hw])
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hsq)]

/-- Positive real-frequency absorptive part of a retarded central pole.
`s = -i ω`, so the pole sits at negative real Laplace frequency. -/
theorem im_heat_kernel (h d u : ℝ) :
    (((h : ℂ)^2 / ((d : ℂ) - Complex.I * (u : ℂ))).im) =
      h^2 * u / (d^2 + u^2) := by
  simp [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, pow_two, div_eq_mul_inv] <;> ring

/-- One complex conjugate sound pole. The sign `c` cancels only after
dividing the absorptive part by the *signed* resonance frequency. -/
theorem im_sound_kernel (b c g u : ℝ) :
    ((Complex.I * (b : ℂ) * (c : ℂ) / ((g : ℂ) - Complex.I * (u : ℂ))).im) =
      b*c*g / (g^2 + u^2) := by
  simp [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, pow_two, div_eq_mul_inv] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral
