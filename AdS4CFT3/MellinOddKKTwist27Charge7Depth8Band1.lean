import AdS4CFT3.MellinOddKKDepthNormalizedTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=7, (q,l)=(8,2) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Depth8Band1
open MellinOddKKTwist27SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 8 2 1 1=7865787387734792453696932314079/5636607809282157510133154073924337664:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next7 7 8 2 1 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge7Depth8Band1
