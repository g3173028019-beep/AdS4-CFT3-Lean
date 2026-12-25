import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=7, (q,l)=(9,0) radial shells 1 through 1

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band1
open MellinOddKKTwist25SourceGrid (next7)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next7 7 9 0 1 1=267516237962031389926347851815407/2247687181620855546148458262232563712:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge7Depth9Band1
