import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=15, (q,l)=(6,1) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band0
open MellinOddKKTwist29SourceGrid (next15)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next15 15 6 1 0 1=55414008853812044085110962731255/53179481568804397273310468753063936:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next15 15 6 1 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge15Depth6Band0
