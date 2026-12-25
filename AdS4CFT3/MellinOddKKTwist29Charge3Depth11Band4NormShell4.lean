import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin0
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin2
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin4
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin5
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin6
import AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin7
/-! Exact original normalized single radial-shell glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4
open MellinOddKKTwist29NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip)
theorem measured : strip grid 3 11 2 4 0 8=21295373307854787602077821664770488409515/21106934228248409788372965397484424537611173888 := by
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 4 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 4 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 4 4 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 4 5 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 2 4 6 1 1]
  rw [MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin0.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin2.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin4.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin5.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin6.measured,
    MellinOddKKTwist29Charge3Depth11Band4NormShell4Spin7.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge3Depth11Band4NormShell4
