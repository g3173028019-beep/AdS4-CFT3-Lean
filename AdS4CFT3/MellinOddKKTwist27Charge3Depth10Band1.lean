import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin5
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin7
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin8
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1Spin9
/-! Exact sum of the disjoint actual spin strips for the unchanged pending original dimensionless band. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured : band grid 3 10 2 1 1=490029148928047548317173632965/157960965287085396401532670505385984 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 0 2 8,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 2 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 4 1 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 5 1 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 6 1 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 7 1 2,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 10 2 1 8 1 1]
  rw [MellinOddKKTwist27Charge3Depth10Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin4.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin5.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin6.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin7.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin8.measured,
    MellinOddKKTwist27Charge3Depth10Band1Spin9.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band1
