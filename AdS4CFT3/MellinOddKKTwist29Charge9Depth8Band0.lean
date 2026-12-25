import AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0Shell0
/-! Actual original absolute radial-band glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
theorem measured : band next9 9 8 2 0 1=39744342791158847611693342576729885483/48675171526880931432452434930921971182993408 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge9Depth8Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth8Band0
