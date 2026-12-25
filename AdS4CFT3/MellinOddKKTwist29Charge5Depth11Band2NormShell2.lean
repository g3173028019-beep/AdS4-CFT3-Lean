import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin9
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 11 1 2 0 10=5060037340444064848057434946113075561881/965118211913239980797239665710171352993890304 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 11 1 2 8 1 1]
  rw [MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin0.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin2.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin4.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin5.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin6.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin7.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin8.measured,
    MellinOddKKTwist29Charge5Depth11Band2NormShell2Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth11Band2NormShell2
