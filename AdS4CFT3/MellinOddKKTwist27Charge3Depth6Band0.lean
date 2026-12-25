import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0Spin6
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured:band grid 3 6 6 0 1=363438152577972362241773/1002653822580103930340966400:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 6 6 0 0 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 6 6 0 2 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 6 6 0 4 2 1]
  rw [MellinOddKKTwist27Charge3Depth6Band0Spin0.measured,
    MellinOddKKTwist27Charge3Depth6Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth6Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth6Band0Spin6.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band0
