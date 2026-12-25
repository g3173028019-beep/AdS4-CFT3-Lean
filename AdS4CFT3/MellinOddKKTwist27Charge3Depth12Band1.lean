import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin9
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin10
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1Spin11
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 12 0 1 1=58384598648291108815506195339846408449/361724046728466038207116123672453741994311680 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 1 10 1 1]
  rw [MellinOddKKTwist27Charge3Depth12Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin4.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin5.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin6.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin7.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin8.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin9.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin10.measured,
    MellinOddKKTwist27Charge3Depth12Band1Spin11.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band1
