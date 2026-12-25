import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# Actual τ=29, p=9, (q,l)=(8,2) radial shells 6 through 7

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band6
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 8 2 6 2=1812816741258746804748208807623/1601275904976118837570972210513838080:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.band_same next9 9 8 2 6 2 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band6
