import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# τ=25, p=5, radial 2, spin 16

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge5Depth2
open MellinOddKKTwist25SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 2 8=row5 2:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge5Depth2
