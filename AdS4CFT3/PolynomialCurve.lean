import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Fintype.BigOperators

/-! Dimension-independent version of the real-parameter polynomial evaluation rule. -/
namespace AdS4CFT3.PolynomialCurve
open MvPolynomial
noncomputable section
/-- Polynomial evaluation along a differentiable coordinate curve. -/
theorem eval_curve_deriv {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) (g : ι → ℝ → ℂ) (v : ι → ℂ)
    (t : ℝ) (hg : ∀ j, HasDerivAt (g j) (v j) t) :
    HasDerivAt (fun u : ℝ => eval (fun j => g j u) p)
      (∑ j : ι, v j * eval (fun k => g k t) (pderiv j p)) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, eval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hg i)
    simp only [map_mul, eval_X, pderiv_mul, map_add, map_mul, eval_X, mul_add,
      Finset.sum_add_distrib] at *
    convert h using 1
    simp [pderiv_X,Pi.single_apply,Finset.sum_ite_eq, ← Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]


end
end AdS4CFT3.PolynomialCurve
