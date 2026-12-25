import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-! Actual τ=27, p=5, radial shell 0, ancestor spins 2..3 in half-spin units.
Only this previously unverified bounded strip of the genuine physical descendant is evaluated. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin2
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip next5 5 11 0 0 2 2=105589428549504239015642385/411146211498095662634688562855936:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next5 5 11 0 0 2 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0Spin2
