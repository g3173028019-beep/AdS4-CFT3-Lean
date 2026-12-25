import AdS4CFT3.MellinOddKKPrimaryAngularNormalization
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Factorial.BigOperators
/-!
# Common positive polynomial denominator and degree for regular outer weights

At fixed depth d and external A, the regular repeated shell
coefficient has a single chosen denominator, containing both
length-d rising ladders. This is a polynomial representation
for the scalar outer weights only, not a bound for the angular
inverse or complete optical cross product.
-/
namespace AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
open Finset Polynomial
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def risingPoly (c:ℚ) (n:ℕ):ℚ[X]:=∏i∈range n,(X+C (c+(i:ℚ)))
def fallingPoly (n:ℕ):ℚ[X]:=∏i∈range n,(X-C (i:ℚ))

theorem risingPoly_eval (c J:ℚ) (n:ℕ):
    (risingPoly c n).eval J=poch (J+c) n:=by
  induction n with
  | zero=>simp [risingPoly,poch]
  | succ n ih=>
    rw [risingPoly,prod_range_succ,eval_mul]
    change (risingPoly c n).eval J*(X+C (c+(n:ℚ)):ℚ[X]).eval J=_
    rw [ih,eval_add,eval_X,eval_C,poch]
    ring

theorem fallingPoly_eval (J n:ℕ) (H:n≤J):
    (fallingPoly n).eval (J:ℚ)=(J.descFactorial n:ℚ):=by
  unfold fallingPoly
  rw [eval_prod,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  simp only [eval_sub,eval_X,eval_C]
  exact (Nat.cast_sub (by have:=mem_range.mp hi;omega)).symm

theorem risingPoly_degree (c:ℚ) (n:ℕ):(risingPoly c n).natDegree≤n:=by
  unfold risingPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _≤∑_i∈range n,(1:ℕ):=by
      apply sum_le_sum
      intro i hi
      exact (natDegree_X_add_C (c+(i:ℚ))).le
    _=n:=by simp

theorem fallingPoly_degree (n:ℕ):(fallingPoly n).natDegree≤n:=by
  unfold fallingPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _≤∑_i∈range n,(1:ℕ):=by
      apply sum_le_sum
      intro i hi
      exact (natDegree_X_sub_C (i:ℚ)).le
    _=n:=by simp

def outerDenominator (A:ℚ) (d:ℕ):ℚ[X]:=
    risingPoly (1/2-d) d*risingPoly (A-d) d

def outerNumerator (A:ℚ) (d s:ℕ):ℚ[X]:=
    C ((-1:ℚ)^s*poch (A-1/2) s/((s.factorial:ℚ)*poch A s))*
      fallingPoly (2*s)*risingPoly (A-s+1/2) s*
        risingPoly (1/2-d) (d-s)*risingPoly (A-d) (d-s)

theorem outerDenominator_eval (A J:ℚ) (d:ℕ):
    (outerDenominator A d).eval J=
      poch (J-d+1/2) d*poch (A+J-d) d:=by
  unfold outerDenominator
  rw [eval_mul,risingPoly_eval,risingPoly_eval,
    show J+(1/2-(d:ℚ))=J-d+1/2 by ring,
    show J+(A-d)=A+J-d by ring]

theorem outerDenominator_positive {A J:ℚ} (HA:1/2<A) (d:ℕ)
    (HJ:2*(d:ℚ)≤J):0<(outerDenominator A d).eval J:=by
  rw [outerDenominator_eval]
  exact mul_pos (positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _)
    (positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _)

theorem outerDenominator_degree (A:ℚ) (d:ℕ):
    (outerDenominator A d).natDegree≤2*d:=by
  unfold outerDenominator
  have H:=natDegree_mul_le_of_le
    (risingPoly_degree (1/2-d) d) (risingPoly_degree (A-d) d)
  exact H.trans (by omega)

theorem outerNumerator_degree_sharp (A:ℚ) (d s:ℕ) (H:s≤d):
    (outerNumerator A d s).natDegree≤2*d+s:=by
  unfold outerNumerator
  have T:=natDegree_mul_le_of_le
    (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le
          (show (C ((-1:ℚ)^s*poch (A-1/2) s/((s.factorial:ℚ)*poch A s)):ℚ[X]).natDegree≤0 by simp)
          (fallingPoly_degree (2*s)))
        (risingPoly_degree (A-s+1/2) s))
      (risingPoly_degree (1/2-d) (d-s)))
    (risingPoly_degree (A-d) (d-s))
  exact T.trans (by omega)

theorem outerNumerator_degree (A:ℚ) (d s:ℕ) (H:s≤d):
    (outerNumerator A d s).natDegree≤3*d:=
  (outerNumerator_degree_sharp A d s H).trans (by omega)

-- New short mathematical polynomial representation; direct OLean check.
end
end AdS4CFT3.MellinOddKKRadialSuccessorWeightRatio
