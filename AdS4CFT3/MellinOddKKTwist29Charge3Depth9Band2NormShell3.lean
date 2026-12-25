import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin6
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 9 4 3 0 7=89470446845361962764212077215/4751344029319838647925971169050624 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 3 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 3 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 3 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 3 5 1 1]
  rw [MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell3Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell3
