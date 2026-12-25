import AdS4CFT3.MellinOddKKMarkedScalarAtDepth
/-!
# Exact top-mark pruning at each low Taylor displacement

A marked descendant has the falling Newton degree M−s−j.
At the nonnegative Taylor displacement x, it contributes only
when M−s−j≤x. Hence the complete original marked shell can be
evaluated using its final min(x,M−s)+1 outer marks. This removes
all dead Mark/Mack scalar terms before arithmetic, especially
near the deepest inward/wide-spin boundary.
-/
namespace AdS4CFT3.MellinOddKKMarkedDisplacementPruning
open Finset
open MellinOddKKMarkedScalarAtDepth (angular scalarMark)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def markedTerm (A T z:ℚ) (s J M D j x:ℕ):ℚ:=
  ∑k∈range (j+1),coeff M D j z*(j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0*
    scalarMark A s J M j k x

/-- The zero occurs before the expensive remaining rising and
beta factors; deleting it preserves the exact original shell. -/
theorem absent (A T z:ℚ) (s J M D j x:ℕ) (h:x<M-j-s):
    markedTerm A T z s J M D j x=0:=by
  unfold markedTerm;apply sum_eq_zero;intro k hk
  unfold scalarMark
  rw [Nat.descFactorial_of_lt h,Nat.cast_zero,mul_zero,zero_mul,zero_mul,mul_zero]

def pruned (A T z:ℚ) (s J M D x:ℕ):ℚ:=
  let e:=min M (2*D);let start:=e-x
  ∑u∈range (min x e+1),markedTerm A T z s J M D (start+u) x

theorem exact (A T z:ℚ) (s J M D x:ℕ) (S:s=M-2*D):
    angular A T z s J M D x=pruned A T z s J M D x:=by
  let e:=min M (2*D)
  let start:=e-x
  have E:e=M-s:=by unfold e;omega
  have Z:e+1=start+(min x e+1):=by unfold start;omega
  change (∑j∈range (e+1),markedTerm A T z s J M D j x)=
    ∑u∈range (min x e+1),markedTerm A T z s J M D (start+u) x
  rw [Z,sum_range_add]
  have H:(∑j∈range start,markedTerm A T z s J M D j x)=0:=by
    apply sum_eq_zero;intro j hj
    exact absent A T z s J M D j x (by have:=mem_range.mp hj;unfold start at this;omega)
  rw [H,zero_add]

#print axioms exact
end
end AdS4CFT3.MellinOddKKMarkedDisplacementPruning
