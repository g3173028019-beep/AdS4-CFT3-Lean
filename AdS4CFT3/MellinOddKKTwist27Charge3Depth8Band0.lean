import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin8
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured:band grid 3 8 4 0 1=384506944196738642486971087/19476158444489940842597918441472:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 4 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 6 2 1]
  rw [MellinOddKKTwist27Charge3Depth8Band0Spin0.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin6.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0
