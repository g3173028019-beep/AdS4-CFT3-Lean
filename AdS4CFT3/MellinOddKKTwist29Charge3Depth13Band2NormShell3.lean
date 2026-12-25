import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin7
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin8
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin9
import AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin10
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 13 0 3 0 11=56018917802368487805861872101734235245329023/794485312046979152192287692812613057784570498252800 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 13 0 3 9 1 1]
  rw [MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin0.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin2.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin4.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin5.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin6.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin7.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin8.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin9.measured,
    MellinOddKKTwist29Charge3Depth13Band2NormShell3Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth13Band2NormShell3
