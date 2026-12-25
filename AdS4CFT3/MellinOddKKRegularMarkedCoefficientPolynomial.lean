import AdS4CFT3.MellinOddKKRegularAngularColumnPolynomial
/-!
# Polynomial Newton mark of a true regular descendant shell

The finite difference has fixed length j+1. In regular spin
j≤M its true discrete Newton coefficient is the restriction
of a polynomial of degree at most D+j in M. This is the
conservative degree bound; it does not rely on an unproved
cancellation of leading coefficients of the finite difference.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKRegularSpinRationalMarks (markedCoeff coeff_exact)
open MellinOddKKRadialSuccessorWeightRatio (fallingPoly fallingPoly_degree)
open MellinOddKKBandLimitedDescendant (coeff)
noncomputable section

def differencePoly (z:ℚ) (D j:ℕ):ℚ[X]:=
  ∑ b∈range (j+1),C ((-1:ℚ)^(j-b)*(j.choose b:ℚ))*columnPoly z D b

def markedPoly (z:ℚ) (D j:ℕ):ℚ[X]:=
  C ((1:ℚ)/j.factorial)*fallingPoly j*differencePoly z D j

theorem differencePoly_eval (z M:ℚ) (D j:ℕ):
    (differencePoly z D j).eval M=
      ∑ b∈range (j+1),(-1:ℚ)^(j-b)*(j.choose b:ℚ)*
        MellinOddKKRegularSpinRationalMarks.column z M D b:=by
  unfold differencePoly
  change (evalRingHom M) _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro b hb
  change (_ : ℚ[X]).eval M = _
  rw [eval_mul,eval_C,columnPoly_eval]

theorem markedPoly_eval (z M:ℚ) (D j:ℕ):
    (markedPoly z D j).eval M=markedCoeff z M D j:=by
  unfold markedPoly markedCoeff
  rw [eval_mul,eval_mul,eval_C,fallingPoly_eval_rational,differencePoly_eval]
  ring

theorem original_mark_exact (z:ℚ) (M D j:ℕ) (H:j≤M):
    coeff M D j z=(markedPoly z D j).eval (M:ℚ):=by
  rw [markedPoly_eval,coeff_exact z M D j H]

theorem differencePoly_degree (z:ℚ) (D j:ℕ):
    (differencePoly z D j).natDegree≤D:=by
  unfold differencePoly
  apply natDegree_sum_le_of_forall_le
  intro b hb
  exact (natDegree_C_mul_le _ _).trans (columnPoly_degree z D b)

theorem markedPoly_degree (z:ℚ) (D j:ℕ):
    (markedPoly z D j).natDegree≤D+j:=by
  unfold markedPoly
  have h:=natDegree_mul_le_of_le
    ((natDegree_C_mul_le ((1:ℚ)/j.factorial) (fallingPoly j)).trans (fallingPoly_degree j))
    (differencePoly_degree z D j)
  exact h.trans (by omega)

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
