import AdS4CFT3.MellinOddKKMarkedDisplacementPruning
/-!
# Factor the genuine live outer column marker before its inner sum

The outer finite difference coefficient, Newton falling factor
and sign are independent of the inner beta summation index.
Evaluate them once, rather than multiplying and re-evaluating
them for every surviving beta term in the original physical
angular shell.
-/
namespace AdS4CFT3.MellinOddKKFactoredLiveMark
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKMarkedDisplacementPruning (markedTerm pruned)
open MellinOddKKMarkedScalarAtDepth (scalarMark)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def live (A T z:ℚ) (s J M D j x:ℕ):ℚ:=
  coeff M D j z*(-1:ℚ)^(M-j)*(x.descFactorial (M-j-s):ℚ)*
    ∑k∈range (j+1),(j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0*
      poch (A+s+x) (j-k)*poch (2*A+(M-k)+s+x) (J-(M-k))

theorem live_exact (A T z:ℚ) (s J M D j x:ℕ):
    live A T z s J M D j x=markedTerm A T z s J M D j x:=by
  unfold live markedTerm
  rw [mul_sum]
  apply sum_congr rfl;intro k hk
  unfold scalarMark;ring

def angular (A T z:ℚ) (s J M D x:ℕ):ℚ:=
  let e:=min M (2*D);let start:=e-x
  ∑u∈range (min x e+1),live A T z s J M D (start+u) x

theorem angular_exact (A T z:ℚ) (s J M D x:ℕ) (S:s=M-2*D):
    angular A T z s J M D x=MellinOddKKMarkedScalarAtDepth.angular A T z s J M D x:=by
  rw [MellinOddKKMarkedDisplacementPruning.exact A T z s J M D x S]
  unfold angular pruned
  dsimp only
  apply sum_congr rfl;intro j hj;rw [live_exact]

#print axioms angular_exact
end
end AdS4CFT3.MellinOddKKFactoredLiveMark
