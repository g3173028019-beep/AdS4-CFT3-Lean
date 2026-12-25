import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# τ=27, p=13, radial 1, spin 12

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge13Depth1
open MellinOddKKTwist27SourceGrid (next13 row13)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next13 13 1 6=row13 1:=by
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge13Depth1
