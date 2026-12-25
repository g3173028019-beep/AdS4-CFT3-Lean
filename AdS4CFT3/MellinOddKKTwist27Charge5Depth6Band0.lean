import AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0Shell0
/-! Complete τ=27, p=5 band from the individually certified
original ancestor spin strips. No other radial block is rechecked. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
theorem measured:band next5 5 6 5 0 1=595221148379450184178204747/1313072285154930664891697633458913280:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add,add_zero]
  rw [MellinOddKKTwist27Charge5Depth6Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth6Band0
