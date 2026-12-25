import AdS4CFT3.MellinOddKKSeventhSpinCharge3
import AdS4CFT3.MellinOddKKSeventhSpinCharge47
import AdS4CFT3.MellinOddKKFifthCompleteMatch
/-!
# Two physical blind-charge checks of the outer seventh-shell primary weights

The sixth-shell spectra at p=3 and p=47 were already available from
the previous checkpoint. Each input is attached by name, not
recomputed. These two systems do not justify a seventh all-charge ray.
-/
namespace AdS4CFT3.MellinOddKKSeventhSpinTwoCharges
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKSeventhSpinCandidates (candidate)
theorem base {q l:ℕ} (d:q+l≤7) (r:q≤2):spectrum 3 q l=candidate 3 q l :=
  MellinOddKKSeventhSpinCharge3.restored MellinOddKKSixthPhysicalSlice.complete d r
theorem far {q l:ℕ} (d:q+l≤7) (r:q≤2):spectrum 47 q l=candidate 47 q l :=
  MellinOddKKSeventhSpinCharge47.restored MellinOddKKFifthCompleteMatch.sixth_held_out d r
theorem two_weights :
    2*spectrum 3 2 5=MellinOddKKSecondSpinTransfer.transfer 10 3 *
      MellinOddKKSeventhSpinCandidates.lead 3 10 ∧
    2*spectrum 47 2 5=MellinOddKKSecondSpinTransfer.transfer 10 47 *
      MellinOddKKSeventhSpinCandidates.lead 47 10 :=
  ⟨MellinOddKKSeventhSpinCharge3.measured_second MellinOddKKSixthPhysicalSlice.complete,
   MellinOddKKSeventhSpinCharge47.measured_second MellinOddKKFifthCompleteMatch.sixth_held_out⟩
end AdS4CFT3.MellinOddKKSeventhSpinTwoCharges
