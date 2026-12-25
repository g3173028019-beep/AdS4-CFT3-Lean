import AdS4CFT3.MellinOddKKSingleSumPhysicalTrial
import AdS4CFT3.MellinOddKKTwist27SourceGrid
/-! Actual τ=27, p=5, radial shell 0, ancestor spins 4..5 in half-spin units.
Only this previously unverified bounded strip of the genuine physical descendant is evaluated. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 140000
theorem measured:strip next5 5 7 4 0 0 2=-13466267266321699906725/172954604038581259047012401152:=by
  rw [←MellinOddKKSingleSumPhysicalTrial.strip_same next5 5 7 4 0 0 2 (by norm_num)]
  decide +kernel
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth7Band0Shell0Spin0
