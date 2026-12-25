import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=9, (q,l)=(8,0) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band4
open MellinOddKKTwist25SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 8 0 4 2=628810291002642363380925684661/244073452859587176563467335237632:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge9Depth8Band4
