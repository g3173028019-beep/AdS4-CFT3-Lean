import AdS4CFT3.MellinOddKKDepthNormalizedTrial
import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# Actual τ=27, p=7, (q,l)=(9,1) radial shells 6 through 8

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge7Depth9Band6
open MellinOddKKTwist27SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 9 1 6 3=4542366143289808503788148014167/1348506672944950202134936639311446016:=by
  rw [←MellinOddKKDepthNormalizedBands.band_same next7 7 9 1 6 3 (by norm_num)]
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge7Depth9Band6
