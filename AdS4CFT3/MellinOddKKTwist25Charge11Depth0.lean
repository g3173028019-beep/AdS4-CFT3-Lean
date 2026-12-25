import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist25SourceGrid
/-!
# τ=25, p=11, radial 0, spin 14

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist25Charge11Depth0
open MellinOddKKTwist25SourceGrid (next11 row11)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next11 11 0 7=row11 0:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist25Charge11Depth0
