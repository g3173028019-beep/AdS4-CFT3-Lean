import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2Spin8
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 10 2 2 0 9=23803283558555586580220859568093951/5041032517854840069599060076236699074560 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 2 7 1 1]
  rw [MellinOddKKTwist27Charge3Depth10Band2Shell2Spin0.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin2.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin4.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin5.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin6.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin7.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell2Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2
