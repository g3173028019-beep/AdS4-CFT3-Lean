import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin9
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1Spin10
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 11 1 1 1=4084248430956490596720617107629433687/5708291866444451226105699825549535774507008 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 0 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 2 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 4 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 5 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 6 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 7 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 8 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 1 9 1 1]
  rw [MellinOddKKTwist27Charge3Depth11Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin4.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin5.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin6.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin7.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin8.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin9.measured,
    MellinOddKKTwist27Charge3Depth11Band1Spin10.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band1
