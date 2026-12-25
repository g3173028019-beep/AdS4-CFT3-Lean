import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=9, (q,l)=(7,3) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth7Band0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 7 3 0 1=12601449674446636693447540834771/72115005994117988292852894215794851840:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next9 9 7 3 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth7Band0
