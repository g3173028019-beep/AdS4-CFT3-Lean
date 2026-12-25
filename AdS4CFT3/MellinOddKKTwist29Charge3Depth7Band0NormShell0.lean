import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 7 6 0 0 8=10754969572267459572635101905187/124989433601693962180769111982735360 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 7 6 0 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 6 0 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 6 0 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 6 0 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 6 0 6 1 1]
  rw [MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin0.measured,
    MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin2.measured,
    MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin4.measured,
    MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin5.measured,
    MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin6.measured,
    MellinOddKKTwist29Charge3Depth7Band0NormShell0Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth7Band0NormShell0
