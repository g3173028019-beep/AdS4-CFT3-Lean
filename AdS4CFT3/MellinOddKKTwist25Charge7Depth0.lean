import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# τ=25, p=7, radial 0, spin 18

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge7Depth0
open MellinOddKKTwist25SourceGrid (next7 row7)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next7 7 0 9=row7 0:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge7Depth0
