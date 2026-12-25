import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=9, (q,l)=(7,3) radial shells 2 through 3

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth7Band2
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 7 3 2 2=244147536984033833065912910764761312767/97337693580911841832827829208275615450398720:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next9 9 7 3 2 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth7Band2
