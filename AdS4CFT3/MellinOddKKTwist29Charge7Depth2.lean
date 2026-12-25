import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist29SourceGrid
/-!
# τ=29, p=7, radial 2, spin 18

The actual closed source is reduced with corrected lower-radial
even band projections only. This is a new original Ward equation.
-/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth2
open MellinOddKKTwist29SourceGrid (next7 row7)
open MellinOddKKClosedTrialRows (trial)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem original:trial next7 7 2 9=row7 2:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.trial_same next7 7 2 9 (by norm_num)]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwist29Charge7Depth2
