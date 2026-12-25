import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin9
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin10
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin11
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0Spin12
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 12 0 0 1=84398315013297849956170798908214564387931/1483068591586710756649176107057060342176677888000 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 0 2 11,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 2 2 9,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 4 1 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 5 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 6 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 7 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 8 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 9 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 10 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 12 0 0 11 1 1]
  rw [MellinOddKKTwist27Charge3Depth12Band0Spin0.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin5.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin6.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin7.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin8.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin9.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin10.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin11.measured,
    MellinOddKKTwist27Charge3Depth12Band0Spin12.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band0
