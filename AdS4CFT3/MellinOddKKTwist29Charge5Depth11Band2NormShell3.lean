import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin8
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 11 1 3 0 9=60781340376897738389336405304412899121/9350285706910031865241322518899533067321344 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 3 7 1 1]
  rw [MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin7.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell3Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell3
