import AdS4CFT3.MellinOddKKRegularSpinRationalMarks
import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioOuterPolynomial
/-!
# Exact spin polynomial for the regular descendant angular column

The original column is a length-D rising product in the spin M,
times a scalar depending only on z,D,b. The polynomial is defined
without changing any original physical angular function. All
coefficients and polynomial identities are over the exact rationals.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKRegularSpinRationalMarks (column fall)
open MellinOddKKRadialSuccessorWeightRatio (risingPoly fallingPoly risingPoly_eval
  risingPoly_degree)
noncomputable section

def columnPoly (z:ℚ) (D b:ℕ):ℚ[X]:=
  C (poch (z+b) D/(poch z D)^2)*risingPoly (z-b) D

theorem columnPoly_eval (z M:ℚ) (D b:ℕ):
    (columnPoly z D b).eval M=column z M D b:=by
  unfold columnPoly column
  rw [eval_mul,eval_C,risingPoly_eval,
    show M+(z-(b:ℚ))=z+M-b by ring]
  simp only [div_eq_mul_inv]
  ring

theorem columnPoly_degree (z:ℚ) (D b:ℕ):
    (columnPoly z D b).natDegree≤D:=by
  unfold columnPoly
  exact (natDegree_mul_le_of_le
    (show (C (poch (z+b) D/(poch z D)^2):ℚ[X]).natDegree≤0 by simp)
    (risingPoly_degree (z-b) D)).trans (by omega)

theorem fallingPoly_eval_rational (M:ℚ) (j:ℕ):
    (fallingPoly j).eval M=fall M j:=by
  unfold fallingPoly fall
  rw [eval_prod]
  apply prod_congr rfl
  intro i hi
  simp only [eval_sub,eval_X,eval_C]

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
