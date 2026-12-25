import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=9, (q,l)=(7,1) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge9Depth7Band0
open MellinOddKKTwist25SourceGrid (next9)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next9 9 7 1 0 1=1425290044086763061747165883989/27303410121569953734561992997339136:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge9Depth7Band0
