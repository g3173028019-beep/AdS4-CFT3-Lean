import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3Spin8
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 1 3 0 9=2648923023217678371256260586304271145/2249507653225059361840456020427850555326464 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 4 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 5 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 6 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 3 7 1 1]
  rw [MellinOddKKTwist27Charge3Depth11Band2Shell3Spin0.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin2.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin4.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin5.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin6.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin7.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3
