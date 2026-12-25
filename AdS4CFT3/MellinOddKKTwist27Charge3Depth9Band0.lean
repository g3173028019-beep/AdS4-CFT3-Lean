import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0Spin9
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 9 3 0 1=345964556816600417359002611/75682506140660278533833181102080 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 9 3 0 8 1 1]
  rw [MellinOddKKTwist27Charge3Depth9Band0Spin0.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin5.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin6.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin7.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin8.measured,
    MellinOddKKTwist27Charge3Depth9Band0Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band0
