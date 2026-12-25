import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=3, (q,l)=(8,3) radial shells 4 through 5

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band4
open MellinOddKKTwist25SourceGrid (next3)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next3 3 8 3 4 2=6507873479466078979278294651/891163290005084191325399853584875520:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge3Depth8Band4
