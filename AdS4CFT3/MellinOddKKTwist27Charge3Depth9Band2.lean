import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell2
import AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2Shell3
/-! Exact original normalized radial-band sum of independently checked shells. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2
open MellinOddKKTwist27NormalizedP3Grid (grid)
open MellinOddKKNormalizedTrialRows (band strip)
theorem measured : band grid 3 9 3 2 2=2814690668916650939682032064913/75628109339371678958636988503162880 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist27Charge3Depth9Band2Shell2.measured,
    MellinOddKKTwist27Charge3Depth9Band2Shell3.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge3Depth9Band2
