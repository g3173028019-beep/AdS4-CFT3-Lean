import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3Spin9
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 12 0 3 0 10=321219608163331878025589800223053681493/1199737415053364992981576544228186962840780800 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 3 8 1 1]
  rw [MellinOddKKTwist27Charge3Depth12Band2Shell3Spin0.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin2.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin4.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin5.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin6.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin7.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin8.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3
