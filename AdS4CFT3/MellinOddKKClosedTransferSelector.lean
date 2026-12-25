import AdS4CFT3.MellinOddKKSameSpinClosedAllDepth
import AdS4CFT3.MellinOddKKDirectNormalizedTransfer
import AdS4CFT3.MellinOddKKSecondRadialActualMiddle
import AdS4CFT3.MellinOddKKSecondRadialClippedMiddle
import AdS4CFT3.MellinOddKKSecondRadialActualLowest
import AdS4CFT3.MellinOddKKFirstRadialActualWaves
/-!
# Select exact closed physical waves before the residual even pivot

The all-depth same-spin wave and all low-depth off-diagonal
waves are explicitly proved. All other even descendants retain
the original displacement-pruned exact pivot. The result changes
only arithmetic cost, not a single physical source term.
-/
namespace AdS4CFT3.MellinOddKKClosedTransferSelector
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKSameSpinClosedAllDepth (closed)
open MellinOddKKFirstRadialPublishedFactor (Y)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
noncomputable section

def computed (p i j d l:ℕ):ℚ:=
  let A:=a₀ (p:ℚ)+i;let J:=2*j
  if j=l then head₀ p i J*closed A J d
  else if d=1 ∧ j=l+1 then head₀ p i J*Y J
  else if d=2 ∧ j=l+1 then head₀ p i J*middle A J
  else if d=2 ∧ j=l+2 then head₀ p i J*lowest J
  else MellinOddKKDisplacementNormalizedPivot.computed p i j d l

theorem exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    computed p i j d l=transfer p i (2*j) d (2*l):=by
  unfold computed
  dsimp only
  split_ifs with E F G H
  · subst l
    exact (MellinOddKKSameSpinClosedAllDepth.actual p i j d hp).symm
  · rcases F with ⟨rfl,rfl⟩
    exact (MellinOddKKFirstRadialActualWaves.lower p i l hp).symm
  · rcases G with ⟨rfl,rfl⟩
    cases l with
    | zero=>simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_one,Nat.cast_ofNat] using
        (MellinOddKKSecondRadialClippedMiddle.actual p i hp).symm
    | succ l=>
      have T:=MellinOddKKSecondRadialActualMiddle.actual p i (l+1+1) hp (by omega)
      simpa only [Nat.add_sub_cancel] using T.symm
  · rcases H with ⟨rfl,rfl⟩
    simpa only [Nat.add_sub_cancel] using
       (MellinOddKKSecondRadialActualLowest.actual p i (l+2) hp (by omega)).symm
  · exact MellinOddKKDisplacementNormalizedPivot.exact p i j d l hp

#print axioms exact
end
end AdS4CFT3.MellinOddKKClosedTransferSelector
