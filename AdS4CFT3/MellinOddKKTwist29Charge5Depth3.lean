import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# τ=29, p=5, radial 3, spin 18

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth3
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 3 9=row5 3:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same next5 5 3 9 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth3
