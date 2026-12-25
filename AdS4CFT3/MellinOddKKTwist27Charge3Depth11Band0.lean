import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin9
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin10
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0Spin11
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 11 1 0 1=520312864589960457139513094649738787/2147442220618637602160146993195789792051200 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 0 2 10,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 2 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 4 1 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 5 1 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 6 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 7 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 8 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 9 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 11 1 0 10 1 1]
  rw [MellinOddKKTwist27Charge3Depth11Band0Spin0.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin5.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin6.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin7.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin8.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin9.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin10.measured,
    MellinOddKKTwist27Charge3Depth11Band0Spin11.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band0
