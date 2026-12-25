import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin4
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin6
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Spin8
import AdS4CFT3.MellinOddKKTwist27NormalizedP3Grid
import AdS4CFT3.MellinOddKKNormalizedTrialRows
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Resumed
open MellinOddKKNormalizedTrialRows (strip band)
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
/-- The saved premises are exactly the named source-hash checked CP54 exports; only the new missing strips are imported in this restored environment. -/
theorem measured (saved8B0K0 : strip grid 3 8 4 0 0 2=-50432304929801505975/27088273838181172903936):band grid 3 8 4 0 1=384506944196738642486971087/19476158444489940842597918441472:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 0 2 7,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 2 2 5,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 4 2 3,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 8 4 0 6 2 1]
  rw [saved8B0K0,
    MellinOddKKTwist27Charge3Depth8Band0Spin2.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin4.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin6.measured,
    MellinOddKKTwist27Charge3Depth8Band0Spin8.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band0Resumed
