import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=3, (q,l)=(7,4) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth7Band4
open MellinOddKKTwist25SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next3 3 7 4 4 2=7642216689563956763175/6729315789512075748134107480064:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge3Depth7Band4
