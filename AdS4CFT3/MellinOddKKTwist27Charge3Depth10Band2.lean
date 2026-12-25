import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2Shell3
/-! Exact original normalized radial-band sum of independently checked shells. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band strip)
theorem measured : band grid 3 10 2 2 2=9977295647716194459752923543150477459/1053575796231661574546203555933470106583040 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist27Charge3Depth10Band2Shell2.measured,
    MellinOddKKTwist27Charge3Depth10Band2Shell3.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth10Band2
