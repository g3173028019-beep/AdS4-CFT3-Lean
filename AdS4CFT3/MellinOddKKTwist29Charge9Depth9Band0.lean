import AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0Shell0
/-! Actual original absolute radial-band glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
theorem measured : band next9 9 9 1 0 1=533307211740581287001763995325013133545/140299023812774449422951135977363328703922176 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge9Depth9Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth9Band0
