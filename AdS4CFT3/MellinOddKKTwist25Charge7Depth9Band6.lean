import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=7, (q,l)=(9,0) radial shells 6 through 8

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band6
open MellinOddKKTwist25SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 9 0 6 3=619865466923989170860053989465/11227378831541010121919497420931072:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band6
