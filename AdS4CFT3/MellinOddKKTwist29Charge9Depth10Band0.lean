import AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0Shell0
/-! Actual original absolute radial-band glue. -/
namespace AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0
open MellinOddKKTwist29SourceGrid (next9)
open MellinOddKKClosedTrialRows (strip)
open MellinOddKKClosedRadialBands (band)
theorem measured : band next9 9 10 0 0 1=82820382837157254897053003988400279129451/4521355259591364092731823718020497897684992000 := by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add]
  rw [MellinOddKKTwist29Charge9Depth10Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist29Charge9Depth10Band0
