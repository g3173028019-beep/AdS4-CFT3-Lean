import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=11, (q,l)=(7,2) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge11Depth7Band1
open MellinOddKKTwist29SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 7 2 1 1=82499905689152376987800388724636751/3233403956128113685820790850307223453696:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next11 11 7 2 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge11Depth7Band1
