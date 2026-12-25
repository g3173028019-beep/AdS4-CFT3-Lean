import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1Spin6
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured:band grid 3 7 5 1 1=14528580531506816352190277743/64919027581358505198572619694080:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 7 5 1 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 5 1 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 7 5 1 4 2 1]
  rw [MellinOddKKTwist27Charge3Depth7Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth7Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth7Band1Spin4.measured,
    MellinOddKKTwist27Charge3Depth7Band1Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth7Band1
