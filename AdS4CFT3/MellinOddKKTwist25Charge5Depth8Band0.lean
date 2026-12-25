import AdS4CFT3.MellinOddKKClosedRadialBands
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# Actual τ=25, p=5, (q,l)=(8,2) radial shells 0 through 0

Only the measured new projected descendants contribute to this
separate exact trace. The original closed source is not recomputed.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band0
open MellinOddKKTwist25SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:band next5 5 8 2 0 1=954068192928395688913121533/6694679605301351828842240750387200:=by
  decide +kernel

#print axioms measured
end AdS4CFT3.MellinOddKKTwist25Charge5Depth8Band0
