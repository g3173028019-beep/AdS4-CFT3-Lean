import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2Spin6
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 8 4 2 0 7=1886597876460744179529652711/25096273314774937069783753949184 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 2 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 2 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 2 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 2 5 1 1]
  rw [MellinOddKKTwist27Charge3Depth8Band2Shell2Spin0.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell2Spin2.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell2Spin4.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell2Spin5.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell2Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2
