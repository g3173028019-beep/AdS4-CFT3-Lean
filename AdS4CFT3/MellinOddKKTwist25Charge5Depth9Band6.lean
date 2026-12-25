import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=5, (q,l)=(9,1) radial shells 6 through 8

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band6
open MellinOddKKTwist25SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 9 1 6 3=879240847679090220771852554673/1287414041261039655220580801535016960:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge5Depth9Band6
