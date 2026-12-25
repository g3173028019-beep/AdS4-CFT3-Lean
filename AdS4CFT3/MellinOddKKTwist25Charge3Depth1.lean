import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# τ=25, p=3, radial 1, spin 20

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge3Depth1
open MellinOddKKTwist25SourceGrid (next3 row3)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next3 3 1 10=row3 1:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge3Depth1
