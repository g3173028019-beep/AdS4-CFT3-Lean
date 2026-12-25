import AdS4CFT3.MellinOddKKDepthNormalizedTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=7, (q,l)=(7,3) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Depth7Band0
open MellinOddKKTwist27SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 7 3 0 1=58248442978600902269298985/726850928575575341417157567184896:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next7 7 7 3 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge7Depth7Band0
