import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-! Actual τ=27, p=5, radial shell 0, ancestor spins 11..11 in half-spin units.
Only this previously unverified bounded strip of the genuine physical descendant is evaluated. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin8
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip next5 5 8 3 0 8 1=101406453687/1180591620717411303424:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next5 5 8 3 0 8 1 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0Spin8
