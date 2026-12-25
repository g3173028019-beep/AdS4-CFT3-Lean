import AdS4CFT3.MellinOddKKDepthNormalizedBands
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=11, (q,l)=(8,0) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band0
open MellinOddKKTwist27SourceGrid (next11)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next11 11 8 0 0 1=319013509577555078722087592226623239/598753634739234624264538801900722585600:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next11 11 8 0 0 1 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge11Depth8Band0
