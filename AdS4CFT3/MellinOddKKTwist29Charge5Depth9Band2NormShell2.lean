import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 9 3 2 0 8=5762199324323109601903389758680909/71882211123737718934108113046352166912 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 2 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 2 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 2 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 2 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 9 3 2 6 1 1]
  rw [MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge5Depth9Band2NormShell2Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth9Band2NormShell2
