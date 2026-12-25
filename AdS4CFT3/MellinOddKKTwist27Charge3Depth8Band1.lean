import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1Spin6
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured:band grid 3 8 4 1 1=4402498319018172079014232975/80339153583521005975716413571072:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 1 0 2 6,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 1 2 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 1 4 2 2]
  rw [MellinOddKKTwist27Charge3Depth8Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth8Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth8Band1Spin4.measured,
    MellinOddKKTwist27Charge3Depth8Band1Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band1
