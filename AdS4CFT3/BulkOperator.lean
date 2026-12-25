import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Geometry-to-field operator bridge
In Euclidean Poincaré coordinates the AdS₄ metric is diagonal, with
g_ii=L²/z² and volume density L⁴/z⁴ on z>0. The radial Fourier-mode
Klein–Gordon expression is derived from the divergence form of the
Laplace–Beltrami operator rather than taken as a polynomial definition.
This local chart calculation does not address global boundary conditions.
-/
namespace AdS4CFT3.BulkOperator
noncomputable section

/-- Positive Euclidean volume density of the four-dimensional conformal metric. -/
def volumeDensity (L z : ℝ) : ℝ := L^4 / z^4

/-- The Euclidean chart metric, diagonal in radial and three boundary directions. -/
def metric (L z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun _ => L^2/z^2)

theorem volumeDensity_eq_sqrt_det (L z : ℝ) (hz : z ≠ 0) :
    volumeDensity L z = Real.sqrt (metric L z).det := by
  unfold metric volumeDensity
  rw [Matrix.det_diagonal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : (L^2 / z^2)^4 = (L^4 / z^4)^2 := by field_simp
  rw [h, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-- Inverse radial metric component. -/
def inverseRadial (L z : ℝ) : ℝ := z^2 / L^2

/-- Fourier reduction of L²(Δ_g - m²) directly in divergence form.
The tangential ordinary Laplacian is represented by its eigenvalue -q². -/
def divergenceKG (L μ q : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  L^2 * (deriv (fun r => volumeDensity L r * inverseRadial L r * deriv f r) z /
    volumeDensity L z - inverseRadial L z * q^2 * f z) - μ * f z

theorem volume_inverse (L z : ℝ) (hL : L ≠ 0) (hz : z ≠ 0) :
    volumeDensity L z * inverseRadial L z = L^2 / z^2 := by
  unfold volumeDensity inverseRadial
  field_simp

theorem divergenceKG_eq (L μ q z : ℝ) (hL : L ≠ 0) (hz : z ≠ 0)
    (f : ℝ → ℝ) (hf : DifferentiableAt ℝ (deriv f) z) :
    divergenceKG L μ q f z =
      z^2 * (deriv (deriv f) z - q^2 * f z) - 2*z*deriv f z - μ*f z := by
  have hcoeff : HasDerivAt (fun r : ℝ => L^2 / r^2)
      (- (2 * L^2 / z^3)) z := by
    have hpow : HasDerivAt (fun r : ℝ => r^2) (2*z) z := by
      convert (hasDerivAt_id z).pow 2 using 1 <;> first | rfl | norm_num [id]
    have hdiv := (hasDerivAt_const z (L^2)).div hpow (pow_ne_zero 2 hz)
    convert hdiv using 1
    field_simp; ring
  have heq : (fun r => volumeDensity L r * inverseRadial L r * deriv f r) =ᶠ[nhds z]
      (fun r => (L^2 / r^2) * deriv f r) := by
    filter_upwards [IsOpen.mem_nhds isOpen_ne hz] with r hr
    rw [volume_inverse L r hL hr]
  have hd : deriv (fun r => (L^2/r^2)*deriv f r) z =
      -(2*L^2/z^3)*deriv f z + (L^2/z^2)*deriv (deriv f) z :=
    (hcoeff.mul hf.hasDerivAt).deriv
  unfold divergenceKG
  rw [heq.deriv_eq, hd]
  unfold volumeDensity inverseRadial
  field_simp
  ring

end
end AdS4CFT3.BulkOperator
#print axioms AdS4CFT3.BulkOperator.volumeDensity_eq_sqrt_det
#print axioms AdS4CFT3.BulkOperator.divergenceKG_eq
