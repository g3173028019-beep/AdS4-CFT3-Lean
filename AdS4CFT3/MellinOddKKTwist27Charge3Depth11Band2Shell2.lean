import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2Spin9
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 1 2 0 10=41413616729802482832887983256907589661/37064256216149735391727981506172332980305920 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 2 8 1 1]
  rw [MellinOddKKTwist27Charge3Depth11Band2Shell2Spin0.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin2.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin4.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin5.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin6.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin7.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin8.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell2Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2
