import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=5, (q,l)=(7,3) radial shells 6 through 6

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth7Band6
open MellinOddKKTwist25SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 7 3 6 1=719773027215002579357/141182416273902538949289574400:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge5Depth7Band6
