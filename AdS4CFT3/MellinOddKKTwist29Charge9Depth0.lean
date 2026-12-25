import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# τ=29, p=9, radial 0, spin 20

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth0
open MellinOddKKTwist29SourceGrid (next9 row9)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next9 9 0 10=row9 0:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same next9 9 0 10 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge9Depth0
