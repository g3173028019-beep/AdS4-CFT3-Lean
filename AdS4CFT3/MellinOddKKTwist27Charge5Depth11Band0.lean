import AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0Shell0
/-! Complete τ=27, p=5 band from the individually certified
original ancestor spin strips. No other radial block is rechecked. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
theorem measured:band next5 5 11 0 0 1=711524487802435899844848235054901650447/993126289008958095970430428832852907707596800:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add,add_zero]
  rw [MellinOddKKTwist27Charge5Depth11Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth11Band0
