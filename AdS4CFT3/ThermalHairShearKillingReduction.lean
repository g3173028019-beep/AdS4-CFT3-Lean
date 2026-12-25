import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Translation-invariant chart check of the odd metric Killing current

Use (t,x,r) as orbit-space coordinates and y as the translational
direction in this planar reduction (not a global symmetry of a compact
hyperbolic quotient): ds²=g_ab dxᵃdxᵇ+r²(dy+A_a dxᵃ)². This is a metric
perturbation, not an additional Maxwell probe. The even real scalar
is y-independent. The horizontal lift cancels every gradient of the
circle radius from the raised Killing curl, leaving r² times dA.
Together with the full volume r²D this fixes the r⁴ weight.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Matrix
open scoped Matrix

abbrev Base := Fin 3
abbrev Fiber := Fin 1
abbrev Space := Sum Base Fiber

def coframe (A : Base→ℝ) : Matrix Space Space ℝ :=
  Matrix.fromBlocks (1 : Matrix Base Base ℝ) 0 (fun (_ : Fiber) j=>A j) 1

def diagonalMetric (D S r : ℝ) : Matrix Space Space ℝ :=
  Matrix.diagonal (Sum.elim ![-D*S,r^2,D/S] (fun _=>r^2))
def fullMetric (A : Base→ℝ) (D S r : ℝ) : Matrix Space Space ℝ :=
  (coframe A).transpose*diagonalMetric D S r*coframe A

lemma coframe_det (A : Base→ℝ) : (coframe A).det=1 := by
  unfold coframe
  exact (Matrix.det_fromBlocks_zero₁₂ (1 : Matrix Base Base ℝ) (fun (_ : Fiber) j=>A j)
    (1 : Matrix Fiber Fiber ℝ)).trans (by simp)

theorem metric_det (A : Base→ℝ) {D S r : ℝ} (s : S≠0) :
    (fullMetric A D S r).det= -(D*r^2)^2 := by
  simp [fullMetric,Matrix.det_mul,Matrix.det_transpose,coframe_det,diagonalMetric,Matrix.det_diagonal,
    Fintype.prod_sum_type,Fin.prod_univ_succ]
  field_simp [s] <;> ring

lemma schwarzschild_volume (A : Base→ℝ) {D S r : ℝ} (d : 0<D) (s : 0<S) :
    Real.sqrt (-(fullMetric A D S r).det)=D*r^2 := by
  rw [metric_det A s.ne',neg_neg,Real.sqrt_sq (mul_nonneg d.le (sq_nonneg _))]

/-- Lift a base tangent vector to the orthogonal complement of the fiber. -/
def fiberPart (A u : Base→ℝ) : ℝ := -∑ i,u i*A i
def connectionForm (A u : Base→ℝ) (w : ℝ) := w+∑ i,A i*u i

lemma horizontal_lift (A u : Base→ℝ) : connectionForm A u (fiberPart A u)=0 := by
  simp [connectionForm,fiberPart,mul_comm]

def horizontalCurl (A u v dρ : Base→ℝ) (ρ : ℝ) (F : Base→Base→ℝ) : ℝ :=
  (∑ i,∑ j,u i*v j*(ρ*F i j+dρ i*A j-dρ j*A i))
    +(∑ i,u i*dρ i)*fiberPart A v-fiberPart A u*(∑ j,v j*dρ j)

theorem raised_killing_curl (A u v dρ : Base→ℝ) (ρ : ℝ) (F : Base→Base→ℝ) :
    horizontalCurl A u v dρ ρ F=ρ*(∑ i,∑ j,u i*v j*F i j) := by
  unfold horizontalCurl fiberPart
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  ring

theorem densitized_curl (A u v dρ : Base→ℝ) (F : Base→Base→ℝ) {D S r : ℝ} (d : 0<D) (s : 0<S) :
    Real.sqrt (-(fullMetric A D S r).det)*horizontalCurl A u v dρ (r^2) F=
      D*r^4*(∑ i,∑ j,u i*v j*F i j) := by
  rw [schwarzschild_volume A d s,raised_killing_curl]; ring

/-- A y-independent scalar has no horizontal-y source in the
trace-reversed Einstein equations. The isotropic potential times the
metric cancels by the same horizontal lift, not by setting A=0. -/
lemma projected_scalar_stress (A u : Base→ℝ) (V ρ γ φu φy : ℝ) (invariant : φy=0) :
    V*ρ*connectionForm A u (fiberPart A u)+γ*φu*φy=0 := by
  rw [horizontal_lift,invariant]; ring

/-- Standard geometric Killing identity in densitized form.
Its Ricci term vanishes for the projected scalar source above. -/
lemma shear_conservation {A u : Base→ℝ} {V ρ γ φu φy volume Ric divCurl : ℝ}
    (invariant : φy=0)
    (einstein : Ric=V*ρ*connectionForm A u (fiberPart A u)+γ*φu*φy)
    (killing : divCurl= -2*volume*Ric) : divCurl=0 := by
  rw [killing,einstein,projected_scalar_stress A u V ρ γ φu φy invariant]; ring

#print axioms densitized_curl
#print axioms shear_conservation
end AdS4CFT3.Scalar.Thermal.Shear
