import AdS4CFT3.MellinOddKKSecondRadialLowestWave
import AdS4CFT3.MellinOddKKDepthNormalizedPivot
/-!
# Actual d=2 transfer to J−4 at every allowed leading spin

The checked normalized observation at x=0 is exactly the first
unit-triangular physical pivot. Its multiplier is the original
absolute head, not a free normalization. Thus the three-shell
rational simplification is attached to the actual original
Mack/Barnes descendant, with no finite-spin interpolation.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialActualLowest
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKDepthNormalizedPivot (computed normalized)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKEvenBandPivot (pivot)
noncomputable section

theorem actual (p i j:ℕ) (hp:1<(p:ℚ)) (hj:2≤j):
    transfer p i (2*j) 2 (2*(j-2))=head₀ p i (2*j)*lowest (2*j:ℕ):=by
  rw [←MellinOddKKDepthNormalizedPivot.exact p i j 2 (j-2) hp]
  unfold computed
  rw [ite_eq_left (show j-2≤j-2 ∧ j-2≤j by omega),Nat.sub_self,pivot]
  simp only [Nat.mul_zero,Nat.add_zero,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  unfold normalized
  let A:=a₀ (p:ℚ)+i
  let s:=2*j-2*2
  have S:2*(j-2)=s:=by unfold s;omega
  change head₀ p i (2*j)*(if s≤2*(j-2) then kernel (A+2) s (2*(j-2))*
    MellinOddKKDepthNormalizedColumn.observation A (2*j) 2 (2*(j-2)-s) else 0)=_
  rw [S,ite_eq_left (by omega),Nat.sub_self]
  have K:kernel (A+2) s s=1:=by simp [kernel,poch]
  rw [K,one_mul,MellinOddKKSecondRadialLowestWave.actual (by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i]) j hj]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSecondRadialActualLowest
