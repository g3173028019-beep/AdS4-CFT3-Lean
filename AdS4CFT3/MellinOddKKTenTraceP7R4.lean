import AdS4CFT3.MellinOddKKTenTraceP7R4Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R4
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP7R4Data
private theorem r0 : strip grid7 7 4 3 0 0 8=27599284599297670431159009905/10444902709591119710637785088 := by
  rw [show strip grid7 7 4 3 0 0 8 = strip grid7 7 4 3 0 0 3+strip grid7 7 4 3 0 3 5 from partition_strip grid7 7 4 3 0 0 3 5, r0s0]
  rw [show strip grid7 7 4 3 0 3 5 = strip grid7 7 4 3 0 3 2+strip grid7 7 4 3 0 5 3 from partition_strip grid7 7 4 3 0 3 2 3, r0s3]
  rw [show strip grid7 7 4 3 0 5 3 = strip grid7 7 4 3 0 5 1+strip grid7 7 4 3 0 6 2 from partition_strip grid7 7 4 3 0 5 1 2, r0s5]
  rw [show strip grid7 7 4 3 0 6 2 = strip grid7 7 4 3 0 6 1+strip grid7 7 4 3 0 7 1 from partition_strip grid7 7 4 3 0 6 1 1, r0s6]
  rw [r0s7]
  norm_num
private theorem r1 : strip grid7 7 4 3 1 0 7=186519015507842032229335405/29084309668196643816603648 := by
  rw [show strip grid7 7 4 3 1 0 7 = strip grid7 7 4 3 1 0 3+strip grid7 7 4 3 1 3 4 from partition_strip grid7 7 4 3 1 0 3 4, r1s0]
  rw [show strip grid7 7 4 3 1 3 4 = strip grid7 7 4 3 1 3 2+strip grid7 7 4 3 1 5 2 from partition_strip grid7 7 4 3 1 3 2 2, r1s3]
  rw [show strip grid7 7 4 3 1 5 2 = strip grid7 7 4 3 1 5 1+strip grid7 7 4 3 1 6 1 from partition_strip grid7 7 4 3 1 5 1 1, r1s5]
  rw [r1s6]
  norm_num
private theorem r2 : strip grid7 7 4 3 2 0 6=285088311869778133549020383201/46421789820404976491723489280 := by
  rw [show strip grid7 7 4 3 2 0 6 = strip grid7 7 4 3 2 0 3+strip grid7 7 4 3 2 3 3 from partition_strip grid7 7 4 3 2 0 3 3, r2s0]
  rw [show strip grid7 7 4 3 2 3 3 = strip grid7 7 4 3 2 3 2+strip grid7 7 4 3 2 5 1 from partition_strip grid7 7 4 3 2 3 2 1, r2s3]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid7 7 4 3 3 0 5=60582203019662724871931/22256129222678790799360 := by
  rw [show strip grid7 7 4 3 3 0 5 = strip grid7 7 4 3 3 0 3+strip grid7 7 4 3 3 3 2 from partition_strip grid7 7 4 3 3 0 3 2, r3s0]
  rw [r3s3]
  norm_num
private theorem r4 : strip grid7 7 4 3 4 0 3=286929610861508704897685/613395742870044615376896 := r4s0
private def totals : ℕ→ℚ
  | 0=>27599284599297670431159009905/10444902709591119710637785088
  | 1=>186519015507842032229335405/29084309668196643816603648
  | 2=>285088311869778133549020383201/46421789820404976491723489280
  | 3=>60582203019662724871931/22256129222678790799360
  | _=>0
theorem measured : trial grid7 7 4 3=row7 4:=by
  have e:∀i,i<4→strip grid7 7 4 3 i 0 (3+(4-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  rw [assemble _ _ _ _ totals _ e r4]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R4
