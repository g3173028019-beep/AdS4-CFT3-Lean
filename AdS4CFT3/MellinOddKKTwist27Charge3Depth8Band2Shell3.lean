import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3Spin5
/-! Exact disjoint original spin-strip sum for one normalized radial shell. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 8 4 3 0 6=120166952697606887850118310701/1853539043391234637868314398818304 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 3 0 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 3 2 2 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 3 4 1 1]
  rw [MellinOddKKTwist27Charge3Depth8Band2Shell3Spin0.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell3Spin2.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell3Spin4.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell3Spin5.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3
