import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# τ=29, p=5, radial 1, spin 22

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth1
open MellinOddKKTwist29SourceGrid (next5 row5)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next5 5 1 11=row5 1:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same next5 5 1 11 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge5Depth1
