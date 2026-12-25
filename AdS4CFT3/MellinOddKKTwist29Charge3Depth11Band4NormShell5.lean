import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin6
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 2 5 0 7=964494108475506845204652143000377089225/1623610325249877676028689645960340349047013376 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 5 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 5 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 5 4 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 5 5 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell5Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell5
