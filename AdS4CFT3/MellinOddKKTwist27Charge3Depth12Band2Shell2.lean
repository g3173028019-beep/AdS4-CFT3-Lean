import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin9
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2Spin10
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 12 0 2 0 11=7483678363016499521253734904320355390184577/29939447192656723399855242661214405657691684864000 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 2 9 1 1]
  rw [MellinOddKKTwist27Charge3Depth12Band2Shell2Spin0.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin2.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin4.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin5.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin6.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin7.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin8.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin9.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell2Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2
