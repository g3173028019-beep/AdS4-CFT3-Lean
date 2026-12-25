import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=9, (q,l)=(10,0) radial shells 6 through 8

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band6
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 10 0 6 3=2543673820542565527473040460933511850889/21839739821679940998676366341968523952128000:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next9 9 10 0 6 3 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band6
