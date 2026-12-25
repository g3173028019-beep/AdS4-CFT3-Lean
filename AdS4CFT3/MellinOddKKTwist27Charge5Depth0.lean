import AdS4CFT3.MellinOddKKDirectNormalizedTrial
import AdS4CFT3.MellinOddKKClosedTrialRows
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-!
# τ=27, p=5, radial 0, spin 22

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth0
open MellinOddKKTwist27SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 0 11=row5 0:=by
  rw [←MellinOddKKDirectNormalizedTrial.trial_same next5 5 0 11 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist27Charge5Depth0
