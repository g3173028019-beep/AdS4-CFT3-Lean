import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin7
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin8
import AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin9
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3
open MellinOddKKTwist29NormalizedP5Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 5 12 0 3 0 10=11212888889501437758382194120356278770091027/6937141970998439288443688494227779456758657843200 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 5 12 0 3 8 1 1]
  rw [MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin7.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin8.measured,
    MellinOddKKTwist29Charge5Depth12Band2NormShell3Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth12Band2NormShell3
