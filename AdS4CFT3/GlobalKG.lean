import AdS4CFT3.GlobalSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Determinant

/-!
# Global Klein–Gordon divergence operator
In global AdS₄ the metric is
L²/cos²ρ (-dt²+dρ²+sin²ρ dΩ²).
On one frequency and angular harmonic, its divergence-form radial part
has radial weight sin²ρ/cos²ρ. This module proves the conversion to the
radial differential operator solved in GlobalSpectrum, with time/angular
eigenvalues as explicit mode inputs.
-/
namespace AdS4CFT3.GlobalKG
open GlobalSpectrum
noncomputable section

def radialWeight (ρ : ℝ) := (Real.sin ρ)^2/(Real.cos ρ)^2

def divergenceOperator (Δ ω : ℝ) (l : ℕ) (f : ℝ → ℝ) (ρ : ℝ) :=
  deriv (fun t => radialWeight t * deriv f t) ρ / radialWeight ρ +
    (ω^2-(l:ℝ)*(l+1)/(Real.sin ρ)^2-Δ*(Δ-3)/(Real.cos ρ)^2)*f ρ

theorem weight_deriv (ρ : ℝ) (hc : Real.cos ρ ≠ 0) :
    HasDerivAt radialWeight (2*Real.sin ρ/(Real.cos ρ)^3) ρ := by
  have hsin := (Real.hasDerivAt_sin ρ).pow 2
  have hcos := (Real.hasDerivAt_cos ρ).pow 2
  have h := hsin.div hcos (pow_ne_zero 2 hc)
  convert h using 1
  · unfold radialWeight
    rfl
  · norm_num
    field_simp
    linear_combination -Real.sin ρ * Real.sin_sq_add_cos_sq ρ

theorem divergence_eq_rhoOperator (Δ ω : ℝ) (l : ℕ) (ρ : ℝ)
    (hs : Real.sin ρ ≠ 0) (hc : Real.cos ρ ≠ 0)
    (f : ℝ → ℝ) (hf : DifferentiableAt ℝ (deriv f) ρ) :
    divergenceOperator Δ ω l f ρ = rhoOperator Δ ω l f ρ := by
  have hd : deriv (fun t => radialWeight t * deriv f t) ρ =
      (2*Real.sin ρ/(Real.cos ρ)^3)*deriv f ρ + radialWeight ρ*deriv (deriv f) ρ :=
    ((weight_deriv ρ hc).mul hf.hasDerivAt).deriv
  unfold divergenceOperator rhoOperator
  rw [hd]
  unfold radialWeight
  field_simp
  ring


/-- Diagonal global coordinate metric (t,ρ,θ,φ), away from the polar
coordinate degeneracies. -/
def globalMetric (L ρ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-L^2/(Real.cos ρ)^2, L^2/(Real.cos ρ)^2,
    L^2*(Real.sin ρ)^2/(Real.cos ρ)^2,
    L^2*(Real.sin ρ)^2*(Real.sin θ)^2/(Real.cos ρ)^2]

theorem global_volume (L ρ θ : ℝ) (hc : Real.cos ρ ≠ 0)
    (hθ : 0 ≤ Real.sin θ) :
    Real.sqrt (-(globalMetric L ρ θ).det) =
      L^4*(Real.sin ρ)^2*Real.sin θ/(Real.cos ρ)^4 := by
  unfold globalMetric
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  have he : -(-L^2/(Real.cos ρ)^2*(L^2/(Real.cos ρ)^2)*
      (L^2*(Real.sin ρ)^2/(Real.cos ρ)^2)*
      (L^2*(Real.sin ρ)^2*(Real.sin θ)^2/(Real.cos ρ)^2)) =
    (L^4*(Real.sin ρ)^2*Real.sin θ/(Real.cos ρ)^4)^2 := by
    field_simp
  change Real.sqrt (-(-L^2/(Real.cos ρ)^2*(L^2/(Real.cos ρ)^2)*(L^2*(Real.sin ρ)^2/(Real.cos ρ)^2)*(L^2*(Real.sin ρ)^2*(Real.sin θ)^2/(Real.cos ρ)^2))) = _
  rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg]
  positivity

/-- The coefficient in the radial divergence is exactly the radial
weight times the positive constant L² sin θ. -/
theorem global_volume_inverse_radial (L ρ θ : ℝ) (hL : L ≠ 0)
    (hc : Real.cos ρ ≠ 0) (hθ : 0 ≤ Real.sin θ) :
    Real.sqrt (-(globalMetric L ρ θ).det) *((Real.cos ρ)^2/L^2) =
      L^2*Real.sin θ*radialWeight ρ := by
  rw [global_volume L ρ θ hc hθ]
  unfold radialWeight
  field_simp

end
end AdS4CFT3.GlobalKG
#print axioms AdS4CFT3.GlobalKG.divergence_eq_rhoOperator

#print axioms AdS4CFT3.GlobalKG.global_volume_inverse_radial
