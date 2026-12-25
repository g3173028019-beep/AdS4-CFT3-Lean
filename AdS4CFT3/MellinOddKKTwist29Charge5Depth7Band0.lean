import AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0Shell0
/-! Actual original absolute radial-band glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0
open MellinOddKKTwist29SourceGrid (next5)
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
theorem measured : band next5 5 7 5 0 1=11644348898349318366127710130079/102414240767715694845746161407165342941184 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge5Depth7Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge5Depth7Band0
