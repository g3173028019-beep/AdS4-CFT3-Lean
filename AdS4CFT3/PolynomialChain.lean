import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace AdS4CFT3.ABJM

/-- Ordinary multivariate chain rule for *arbitrary polynomial substitutions*;
    rotation and complex coordinate calculations can share this derivation. -/
theorem pderiv_aeval_rule {ι τ : Type*} [Fintype ι] (f : ι → MvPolynomial τ ℂ)
    (j : τ) (p : MvPolynomial ι ℂ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval f p) =
      ∑ i, MvPolynomial.pderiv j (f i) * MvPolynomial.aeval f (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p t hp =>
    simp only [map_mul, MvPolynomial.pderiv_mul, hp, MvPolynomial.aeval_X, map_add, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, mul_ite, Finset.sum_ite_eq,
        mul_comm]

end AdS4CFT3.ABJM

#print axioms AdS4CFT3.ABJM.pderiv_aeval_rule
