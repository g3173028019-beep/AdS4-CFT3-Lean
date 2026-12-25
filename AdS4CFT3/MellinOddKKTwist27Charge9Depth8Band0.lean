import AdS4CFT3.MellinOddKKDepthNormalizedTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=9, (q,l)=(8,1) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge9Depth8Band0
open MellinOddKKTwist27SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 8 1 0 1=7602657897124154077483354001932457/534587652550219516382425817812335329280:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next9 9 8 1 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge9Depth8Band0
