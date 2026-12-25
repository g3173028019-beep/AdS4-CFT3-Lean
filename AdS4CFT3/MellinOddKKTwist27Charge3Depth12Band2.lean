import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2Shell3
/-! Exact original normalized radial-band sum of independently checked shells. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band strip)
theorem measured : band grid 3 12 0 2 2=1937464210591555817172791046110832501480299/3742430899082090424981905332651800707211460608000 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist27Charge3Depth12Band2Shell2.measured,
    MellinOddKKTwist27Charge3Depth12Band2Shell3.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth12Band2
