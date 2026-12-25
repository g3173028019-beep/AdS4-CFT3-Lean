import AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0Shell0
/-! Complete τ=27, p=5 band from the individually certified
original ancestor spin strips. No other radial block is rechecked. -/
namespace AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0
open MellinOddKKTwist27SourceGrid (next5)
open MellinOddKKClosedRadialBands (band)
theorem measured:band next5 5 10 1 0 1=522833315628236516255878581118415951/3417208736374909577532663841145300327596032:=by
  simp only [band,MellinOddKKTriangularReplay.addTerms,Nat.add_zero,zero_add,add_zero]
  rw [MellinOddKKTwist27Charge5Depth10Band0Shell0.measured] <;> norm_num
#print axioms measured
end AdS4CFT3.MellinOddKKTwist27Charge5Depth10Band0
