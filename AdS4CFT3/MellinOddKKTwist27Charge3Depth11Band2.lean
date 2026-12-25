import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2Shell3
/-! Exact original normalized radial-band sum of independently checked shells. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band strip)
theorem measured : band grid 3 11 1 2 2=29090138157424066750876718677686963566137/12675975625923209503970969675110937879264624640 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist27Charge3Depth11Band2Shell2.measured,
    MellinOddKKTwist27Charge3Depth11Band2Shell3.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth11Band2
