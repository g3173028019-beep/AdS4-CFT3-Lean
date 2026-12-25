import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1Spin0
import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1Spin2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1Spin4
/-! Exact dimensionless radial band from the disjoint already measured original spin strips. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (strip band)
theorem measured:band grid 3 6 6 1 1=750076678440264970119677599/839762682563740245817772998656:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKNormalizedTrialRows.strip_append grid 3 6 6 1 0 2 4,
    MellinOddKKNormalizedTrialRows.strip_append grid 3 6 6 1 2 2 2]
  rw [MellinOddKKTwist27Charge3Depth6Band1Spin0.measured,
    MellinOddKKTwist27Charge3Depth6Band1Spin2.measured,
    MellinOddKKTwist27Charge3Depth6Band1Spin4.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth6Band1
