import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=9, (q,l)=(9,1) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band4
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 9 1 4 2=257659162479353563843751804262720567171/3961398218219047591128672954523888144875520:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next9 9 9 1 4 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band4
