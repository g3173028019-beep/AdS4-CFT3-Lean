import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
/-!
# Physical descendant transfer after removing its common Ward head

All spin-length absolute factors are carried by the already
proved original Ward head. The remaining coefficient is the
all-depth closed diagonal or one of the checked low-depth
waves, otherwise the exact normalized pruned-shell readout.
-/
namespace AdS4CFT3.MellinOddKKRelativePhysicalTransfer
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKSameSpinClosedAllDepth (closed)
open MellinOddKKFirstRadialPublishedFactor (Y)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

def relative (p i j d l:ℕ):ℚ:=
  let A:=a₀ (p:ℚ)+i;let J:=2*j
  if j=l then closed A J d
  else if d=1 ∧ j=l+1 then Y J
  else if d=2 ∧ j=l+1 then middle A J
  else if d=2 ∧ j=l+2 then lowest J
  else if j-d≤l ∧ l≤j then direct A J d (2*l) else 0

theorem factored (p i j d l:ℕ) (hp:1<(p:ℚ)):
    head₀ p i (2*j)*relative p i j d l=transfer p i (2*j) d (2*l):=by
  unfold relative
  dsimp only
  split_ifs with E F G H I
  · subst l
    exact (MellinOddKKSameSpinClosedAllDepth.actual p i j d hp).symm
  · rcases F with ⟨rfl,rfl⟩
    exact (MellinOddKKFirstRadialActualWaves.lower p i l hp).symm
  · rcases G with ⟨rfl,rfl⟩
    cases l with
    | zero=>simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_one,Nat.cast_ofNat] using
        (MellinOddKKSecondRadialClippedMiddle.actual p i hp).symm
    | succ l=>
      simpa only [Nat.add_sub_cancel] using
        (MellinOddKKSecondRadialActualMiddle.actual p i (l+1+1) hp (by omega)).symm
  · rcases H with ⟨rfl,rfl⟩
    simpa only [Nat.add_sub_cancel] using
      (MellinOddKKSecondRadialActualLowest.actual p i (l+2) hp (by omega)).symm
  · exact (MellinOddKKPrunedShellPhysicalTransfer.actual_in_band p i j d (2*l) hp (by omega)).symm
  · rw [mul_zero]
    unfold transfer MellinOddKKCollinearBandProjection.band MellinOddKKRationalDescendantCollinearExpansion.low
    rw [ite_eq_right (by omega)]

#print axioms factored
end
end AdS4CFT3.MellinOddKKRelativePhysicalTransfer
