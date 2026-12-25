import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# τ=25, p=9, radial 3, spin 10

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge9Depth3
open MellinOddKKTwist25SourceGrid (next9 row9)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next9 9 3 5=row9 3:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge9Depth3
