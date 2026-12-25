import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 9 4 2 0 8=604230943339000008001433956349635/30332580283177849928359399943219183616 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 2 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 2 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 2 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 2 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 4 2 6 1 1]
  rw [MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge3Depth9Band2NormShell2Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth9Band2NormShell2
