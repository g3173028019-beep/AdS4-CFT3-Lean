import AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0Shell0
/-! Actual original absolute radial-band glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0
open MellinOddKKTwist29SourceGrid (next7)
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
theorem measured : band next7 7 7 4 0 1=352422388650719557443636342215/74950296828074763900947965270432940032 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge7Depth7Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge7Depth7Band0
