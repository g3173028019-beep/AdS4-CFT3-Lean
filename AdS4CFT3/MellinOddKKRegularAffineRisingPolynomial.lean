import AdS4CFT3.MellinOddKKRadialSuccessorWeightRatioOuterPolynomial
/-!
# Affine rising products in the spin variable

The marked beta sum has two shifted ladders with slopes 1 and 2.
A fixed-length affine rising product is precisely a polynomial
of degree at most that length, evaluated at the physical spin.
-/
namespace AdS4CFT3.MellinOddKKRegularAngularPolynomial
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

def affineRisingPoly (s c:ℚ) (n:ℕ):ℚ[X]:=
  ∏ i∈range n,(C s*X+C (c+(i:ℚ)))

theorem affineRisingPoly_eval (s c M:ℚ) (n:ℕ):
    (affineRisingPoly s c n).eval M=poch (s*M+c) n:=by
  induction n with
  | zero=>simp [affineRisingPoly,poch]
  | succ n ih=>
    rw [affineRisingPoly,prod_range_succ,eval_mul]
    change (affineRisingPoly s c n).eval M*
      (C s*X+C (c+(n:ℚ)):ℚ[X]).eval M=_
    rw [ih,eval_add,eval_mul,eval_C,eval_C,eval_X,poch]
    ring

theorem affineRisingPoly_degree (s c:ℚ) (n:ℕ):
    (affineRisingPoly s c n).natDegree≤n:=by
  unfold affineRisingPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _≤∑ _i∈range n,(1:ℕ):=by
      apply sum_le_sum
      intro i hi
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · simp
    _=n:=by simp

end
end AdS4CFT3.MellinOddKKRegularAngularPolynomial
