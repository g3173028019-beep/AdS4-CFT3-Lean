import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin9
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin10
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 12 0 2 0 11=67314093020777770545304451307547203977143951/53202141431717353941447836572273195833788203008000 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 2 9 1 1]
  rw [MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin8.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin9.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell2Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell2
