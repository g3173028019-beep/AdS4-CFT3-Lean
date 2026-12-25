import AdS4CFT3.MellinOddKKTenTraceP3R8Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R8
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R8Data
private theorem r0 : strip grid3 3 8 1 0 0 10=52807308450973891684195754763263/157153727637769064736397164093112320 := by
  rw [show strip grid3 3 8 1 0 0 10 = strip grid3 3 8 1 0 0 5+strip grid3 3 8 1 0 5 5 from partition_strip grid3 3 8 1 0 0 5 5, r0s0]
  rw [show strip grid3 3 8 1 0 5 5 = strip grid3 3 8 1 0 5 2+strip grid3 3 8 1 0 7 3 from partition_strip grid3 3 8 1 0 5 2 3, r0s5]
  rw [show strip grid3 3 8 1 0 7 3 = strip grid3 3 8 1 0 7 1+strip grid3 3 8 1 0 8 2 from partition_strip grid3 3 8 1 0 7 1 2, r0s7]
  rw [show strip grid3 3 8 1 0 8 2 = strip grid3 3 8 1 0 8 1+strip grid3 3 8 1 0 9 1 from partition_strip grid3 3 8 1 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 8 1 1 0 9=20994596237372470322835674159593/25256849084641456832635258514964480 := by
  rw [show strip grid3 3 8 1 1 0 9 = strip grid3 3 8 1 1 0 5+strip grid3 3 8 1 1 5 4 from partition_strip grid3 3 8 1 1 0 5 4, r1s0]
  rw [show strip grid3 3 8 1 1 5 4 = strip grid3 3 8 1 1 5 2+strip grid3 3 8 1 1 7 2 from partition_strip grid3 3 8 1 1 5 2 2, r1s5]
  rw [show strip grid3 3 8 1 1 7 2 = strip grid3 3 8 1 1 7 1+strip grid3 3 8 1 1 8 1 from partition_strip grid3 3 8 1 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 8 1 2 0 8=8559602820617980405288857025/8124905495978409826674945294336 := by
  rw [show strip grid3 3 8 1 2 0 8 = strip grid3 3 8 1 2 0 5+strip grid3 3 8 1 2 5 3 from partition_strip grid3 3 8 1 2 0 5 3, r2s0]
  rw [show strip grid3 3 8 1 2 5 3 = strip grid3 3 8 1 2 5 2+strip grid3 3 8 1 2 7 1 from partition_strip grid3 3 8 1 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 8 1 3 0 7=14247973455585539619744882125/16616348082000958442523196391424 := by
  rw [show strip grid3 3 8 1 3 0 7 = strip grid3 3 8 1 3 0 5+strip grid3 3 8 1 3 5 2 from partition_strip grid3 3 8 1 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 8 1 4 0 6=8817206389257373656552930119/18462608980001064936136884879360 := by
  rw [show strip grid3 3 8 1 4 0 6 = strip grid3 3 8 1 4 0 5+strip grid3 3 8 1 4 5 1 from partition_strip grid3 3 8 1 4 0 5 1, r4s0]
  rw [r4s5]
  norm_num
private theorem r5 : strip grid3 3 8 1 5 0 5=447377316439864652802006697/2443580600294258594488705351680 := r5s0
private theorem r6 : strip grid3 3 8 1 6 0 4=71802395331566821154282399/1541555730263760793007523102720 := r6s0
private theorem r7 : strip grid3 3 8 1 7 0 3=7070837718763597505/992907381008401111711744 := r7s0
private theorem r8 : strip grid3 3 8 1 8 0 1=129175439645765625/260637018948443865874432 := r8s0
private def totals : ℕ→ℚ
  | 0=>52807308450973891684195754763263/157153727637769064736397164093112320
  | 1=>20994596237372470322835674159593/25256849084641456832635258514964480
  | 2=>8559602820617980405288857025/8124905495978409826674945294336
  | 3=>14247973455585539619744882125/16616348082000958442523196391424
  | 4=>8817206389257373656552930119/18462608980001064936136884879360
  | 5=>447377316439864652802006697/2443580600294258594488705351680
  | 6=>71802395331566821154282399/1541555730263760793007523102720
  | 7=>7070837718763597505/992907381008401111711744
  | _=>0
theorem measured : trial grid3 3 8 1=row3 8:=by
  have e:∀i,i<8→strip grid3 3 8 1 i 0 (1+(8-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
  rw [assemble _ _ _ _ totals _ e r8]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R8
