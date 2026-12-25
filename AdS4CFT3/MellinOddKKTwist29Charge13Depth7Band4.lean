import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=13, (q,l)=(7,1) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band4
open MellinOddKKTwist29SourceGrid (next13)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next13 13 7 1 4 2=397929065118966182152092998784471/215636312458871488943606473907240960:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next13 13 7 1 4 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge13Depth7Band4
