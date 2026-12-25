import AdS4CFT3.D4VacuumFinitePotential
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Actual second derivative of the finite-N sextic action

Identify the mass coefficient with the real directional Hessian,
rather than declaring a quadratic form by fiat. The sextic potential
has a smooth real polynomial remainder after exact division by t²
at a vacuum, including directions with zero coefficient. This avoids
treating a formal leading-power expansion as differentiability. -/
noncomputable section
namespace AdS4CFT3.D4VacuumActualHessian
open D4VacuumMatterVariation (Field Tensor project tangent raw size quadratic)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumFinitePotential (blockValue)
open ABJM (normalizedPotential)

def path {n : ℕ} (Y Z : Field n) (t : ℝ) := normalizedPotential (Y+t • Z)
def residual {n : ℕ} (Y Z : Field n) (t : ℝ) :=
  size (project n (tangent Y Z)+t • project n (tangent Z Y)+t^2 • project n (raw Z))

theorem residual_zero {n : ℕ} (Y Z : Field n) : residual Y Z 0=quadratic Y Z := by
  simp [residual,quadratic]

theorem smooth_square_curve {n : ℕ} (A B C : Tensor n) :
    ContDiff ℝ 2 (fun t:ℝ=>size (A+t • B+t^2 • C)) := by
  simp only [size,ABJM.hilbertSchmidtSq,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  fun_prop

theorem residual_C2 {n : ℕ} (Y Z : Field n) : ContDiff ℝ 2 (residual Y Z) :=
  smooth_square_curve _ _ _

theorem factor {n : ℕ} {Y : Field n} (h : normalizedPotential Y=0) (Z : Field n) :
    path Y Z=fun t:ℝ=>t^2*residual Y Z t :=
  funext (D4VacuumMatterVariation.vacuum_factorization h Z)

theorem second_of_double_root (f : ℝ→ℝ) (smooth : ContDiff ℝ 2 f) :
    deriv (fun t=>t^2*f t) 0=0 ∧ deriv (deriv (fun t=>t^2*f t)) 0=2*f 0 := by
  have D:=smooth.differentiable (by norm_num)
  have dD:Differentiable ℝ (deriv f):=(smooth.deriv' (n:=1)).differentiable (by simp)
  have first (t:ℝ) : deriv (fun t=>t^2*f t) t=2*t*f t+t^2*deriv f t := by
    simpa [Pi.mul_def] using ((hasDerivAt_pow 2 t).mul (D t).hasDerivAt).deriv
  refine ⟨by simp [first],?_⟩
  rw [show deriv (fun t=>t^2*f t)=fun t=>2*t*f t+t^2*deriv f t from funext first]
  have E (t:ℝ) : HasDerivAt (fun t:ℝ=>2*t*f t+t^2*deriv f t)
      ((2*f t+2*t*deriv f t)+(2*t*deriv f t+t^2*deriv (deriv f) t)) t := by
    simpa [Pi.mul_def,Pi.add_def] using (((hasDerivAt_id' t).const_mul 2).mul (D t).hasDerivAt).add
      ((hasDerivAt_pow 2 t).mul (dD t).hasDerivAt)
  simpa using (E 0).deriv

theorem actual {n : ℕ} {Y : Field n} (h : normalizedPotential Y=0) (Z : Field n) :
    deriv (path Y Z) 0=0 ∧ deriv (deriv (path Y Z)) 0=2*quadratic Y Z := by
  rw [factor h]
  simpa [residual_zero] using second_of_double_root (residual Y Z) (residual_C2 Y Z)

theorem diagonal_hessian {n : ℕ} (v : Fin n→V) (Z : Field n) :
    deriv (deriv (path (diagonalField v) Z)) 0=
      2*∑ i,∑ j,if i < j then blockValue (v i) (v j) (block Z i j) else 0 := by
  rw [(actual (Y:=diagonalField v) (ABJM.diagonal_vacuum v) Z).2,D4VacuumFinitePotential.all_pairs]

end AdS4CFT3.D4VacuumActualHessian
#print axioms AdS4CFT3.D4VacuumActualHessian.diagonal_hessian
