import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=15, (q,l)=(7,0) radial shells 6 through 6

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge15Depth7Band6
open MellinOddKKTwist29SourceGrid (next15)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next15 15 7 0 6 1=17578771848979249787/3792799101880369152000:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next15 15 7 0 6 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge15Depth7Band6
