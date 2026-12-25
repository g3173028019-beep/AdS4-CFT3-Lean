import AdS4CFT3.MellinOddKKTenTraceP3R2Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R2
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R2Data
private theorem r0 : strip grid3 3 2 7 0 0 10=17133919029338985019633997/7398666229943611236024320 := by
  rw [show strip grid3 3 2 7 0 0 10 = strip grid3 3 2 7 0 0 5+strip grid3 3 2 7 0 5 5 from partition_strip grid3 3 2 7 0 0 5 5, r0s0]
  rw [show strip grid3 3 2 7 0 5 5 = strip grid3 3 2 7 0 5 2+strip grid3 3 2 7 0 7 3 from partition_strip grid3 3 2 7 0 5 2 3, r0s5]
  rw [show strip grid3 3 2 7 0 7 3 = strip grid3 3 2 7 0 7 1+strip grid3 3 2 7 0 8 2 from partition_strip grid3 3 2 7 0 7 1 2, r0s7]
  rw [show strip grid3 3 2 7 0 8 2 = strip grid3 3 2 7 0 8 1+strip grid3 3 2 7 0 9 1 from partition_strip grid3 3 2 7 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 2 7 1 0 9=6204065092723956647135761/2322837072191598876426240 := by
  rw [show strip grid3 3 2 7 1 0 9 = strip grid3 3 2 7 1 0 5+strip grid3 3 2 7 1 5 4 from partition_strip grid3 3 2 7 1 0 5 4, r1s0]
  rw [show strip grid3 3 2 7 1 5 4 = strip grid3 3 2 7 1 5 2+strip grid3 3 2 7 1 7 2 from partition_strip grid3 3 2 7 1 5 2 2, r1s5]
  rw [show strip grid3 3 2 7 1 7 2 = strip grid3 3 2 7 1 7 1+strip grid3 3 2 7 1 8 1 from partition_strip grid3 3 2 7 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 2 7 2 0 7=393115177600970501497447/464567414438319775285248 := by
  rw [show strip grid3 3 2 7 2 0 7 = strip grid3 3 2 7 2 0 5+strip grid3 3 2 7 2 5 2 from partition_strip grid3 3 2 7 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private def totals : ℕ→ℚ
  | 0=>17133919029338985019633997/7398666229943611236024320
  | 1=>6204065092723956647135761/2322837072191598876426240
  | _=>0
theorem measured : trial grid3 3 2 7=row3 2:=by
  have e:∀i,i<2→strip grid3 3 2 7 i 0 (7+(2-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
  rw [assemble _ _ _ _ totals _ e r2]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R2
