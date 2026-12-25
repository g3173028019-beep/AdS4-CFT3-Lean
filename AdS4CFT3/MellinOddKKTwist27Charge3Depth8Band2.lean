import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2Shell3
/-! Exact original normalized radial-band sum of independently checked shells. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band strip)
theorem measured : band grid 3 8 4 2 2=908269885506726477883829313247/6487386651869321232539100395864064 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist27Charge3Depth8Band2Shell2.measured,
    MellinOddKKTwist27Charge3Depth8Band2Shell3.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth8Band2
