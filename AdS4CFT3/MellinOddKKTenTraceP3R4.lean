import AdS4CFT3.MellinOddKKTenTraceP3R4Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R4
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R4Data
private theorem r0 : strip grid3 3 4 5 0 0 10=8098412468744474825651094709/15569568247637586894808678400 := by
  rw [show strip grid3 3 4 5 0 0 10 = strip grid3 3 4 5 0 0 5+strip grid3 3 4 5 0 5 5 from partition_strip grid3 3 4 5 0 0 5 5, r0s0]
  rw [show strip grid3 3 4 5 0 5 5 = strip grid3 3 4 5 0 5 2+strip grid3 3 4 5 0 7 3 from partition_strip grid3 3 4 5 0 5 2 3, r0s5]
  rw [show strip grid3 3 4 5 0 7 3 = strip grid3 3 4 5 0 7 1+strip grid3 3 4 5 0 8 2 from partition_strip grid3 3 4 5 0 7 1 2, r0s7]
  rw [show strip grid3 3 4 5 0 8 2 = strip grid3 3 4 5 0 8 1+strip grid3 3 4 5 0 9 1 from partition_strip grid3 3 4 5 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 4 5 1 0 9=129334611446792700196359991/138586266819631267964780544 := by
  rw [show strip grid3 3 4 5 1 0 9 = strip grid3 3 4 5 1 0 5+strip grid3 3 4 5 1 5 4 from partition_strip grid3 3 4 5 1 0 5 4, r1s0]
  rw [show strip grid3 3 4 5 1 5 4 = strip grid3 3 4 5 1 5 2+strip grid3 3 4 5 1 7 2 from partition_strip grid3 3 4 5 1 5 2 2, r1s5]
  rw [show strip grid3 3 4 5 1 7 2 = strip grid3 3 4 5 1 7 1+strip grid3 3 4 5 1 8 1 from partition_strip grid3 3 4 5 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 4 5 2 0 8=4815809233875000971717866897/6773674467111860314098892800 := by
  rw [show strip grid3 3 4 5 2 0 8 = strip grid3 3 4 5 2 0 5+strip grid3 3 4 5 2 5 3 from partition_strip grid3 3 4 5 2 0 5 3, r2s0]
  rw [show strip grid3 3 4 5 2 5 3 = strip grid3 3 4 5 2 5 2+strip grid3 3 4 5 2 7 1 from partition_strip grid3 3 4 5 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 4 5 3 0 7=3580518196051363106438807/13611151205499499532255232 := by
  rw [show strip grid3 3 4 5 3 0 7 = strip grid3 3 4 5 3 0 5+strip grid3 3 4 5 3 5 2 from partition_strip grid3 3 4 5 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 4 5 4 0 5=388611954368430425831255/9957282018837991618772992 := r4s0
private def totals : ℕ→ℚ
  | 0=>8098412468744474825651094709/15569568247637586894808678400
  | 1=>129334611446792700196359991/138586266819631267964780544
  | 2=>4815809233875000971717866897/6773674467111860314098892800
  | 3=>3580518196051363106438807/13611151205499499532255232
  | _=>0
theorem measured : trial grid3 3 4 5=row3 4:=by
  have e:∀i,i<4→strip grid3 3 4 5 i 0 (5+(4-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  rw [assemble _ _ _ _ totals _ e r4]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R4
