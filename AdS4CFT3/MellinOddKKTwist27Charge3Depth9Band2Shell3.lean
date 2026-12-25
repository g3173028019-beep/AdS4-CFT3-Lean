import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3Spin6
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 9 3 3 0 7=10259073576846939426569591723/568632401047907360591255552655360 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 3 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 3 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 3 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 3 5 1 1]
  rw [MellinOddKKTwist27Charge3Depth9Band2Shell3Spin0.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell3Spin2.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell3Spin4.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell3Spin5.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell3Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3
