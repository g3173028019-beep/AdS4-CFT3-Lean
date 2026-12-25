import AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0Shell0
/-! Complete τ=27, p=5 band from the individually certified
original ancestor spin strips. No other radial block is rechecked. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
theorem measured:band next5 5 8 3 0 1=96512136999017074542703735781/11773017626877048296951109154378874880:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add,add_zero]
  rw [MellinOddKKTwist27Charge5Depth8Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth8Band0
