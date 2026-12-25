import AdS4CFT3.MellinOddKKPrunedShellPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-! Actual τ=27, p=5, radial shell 0, ancestor spins 5..6 in half-spin units.
Only this previously unverified bounded strip of the genuine physical descendant is evaluated. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin4
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip next5 5 10 1 0 4 2=128856142347011658628391385/789991097667802697646566866419712:=by
  rw [←MellinOddKKPrunedShellPhysicalTrial.strip_same next5 5 10 1 0 4 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0Spin4
