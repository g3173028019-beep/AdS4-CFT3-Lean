import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# τ=27, p=13, radial 0, spin 14

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth0
open MellinOddKKTwist27SourceGrid (next13 row13)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next13 13 0 7=row13 0:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge13Depth0
