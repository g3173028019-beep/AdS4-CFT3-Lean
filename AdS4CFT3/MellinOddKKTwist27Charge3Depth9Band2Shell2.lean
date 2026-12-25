import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2Spin7
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 9 3 2 0 8=3877630703732641700396460871/202214196094576681707585530757120 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 2 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 2 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 2 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 2 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 2 6 1 1]
  rw [MellinOddKKTwist27Charge3Depth9Band2Shell2Spin0.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell2Spin2.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell2Spin4.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell2Spin5.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell2Spin6.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell2Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2
