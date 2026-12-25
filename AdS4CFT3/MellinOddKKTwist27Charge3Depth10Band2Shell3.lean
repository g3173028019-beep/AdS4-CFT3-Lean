import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3Spin7
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 10 2 3 0 8=119503329765362562457877780540345/25169034788142894757434389773852606464 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 3 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 3 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 3 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 3 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 3 6 1 1]
  rw [MellinOddKKTwist27Charge3Depth10Band2Shell3Spin0.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3Spin2.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3Spin4.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3Spin5.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3Spin6.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3
