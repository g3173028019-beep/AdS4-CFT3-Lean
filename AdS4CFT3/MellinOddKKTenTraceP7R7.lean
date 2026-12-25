import AdS4CFT3.MellinOddKKTenTraceP7R7Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R7
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP7R7Data
private theorem r0 : strip grid7 7 7 0 0 0 8=51598113110634098574452203/114189313352871169852409118720 := by
  rw [show strip grid7 7 7 0 0 0 8 = strip grid7 7 7 0 0 0 3+strip grid7 7 7 0 0 3 5 from partition_strip grid7 7 7 0 0 0 3 5, r0s0]
  rw [show strip grid7 7 7 0 0 3 5 = strip grid7 7 7 0 0 3 2+strip grid7 7 7 0 0 5 3 from partition_strip grid7 7 7 0 0 3 2 3, r0s3]
  rw [show strip grid7 7 7 0 0 5 3 = strip grid7 7 7 0 0 5 1+strip grid7 7 7 0 0 6 2 from partition_strip grid7 7 7 0 0 5 1 2, r0s5]
  rw [show strip grid7 7 7 0 0 6 2 = strip grid7 7 7 0 0 6 1+strip grid7 7 7 0 0 7 1 from partition_strip grid7 7 7 0 0 6 1 1, r0s6]
  rw [r0s7]
  norm_num
private theorem r1 : strip grid7 7 7 0 1 0 7=24358770035446842654342953/15602790792143327864448614400 := by
  rw [show strip grid7 7 7 0 1 0 7 = strip grid7 7 7 0 1 0 3+strip grid7 7 7 0 1 3 4 from partition_strip grid7 7 7 0 1 0 3 4, r1s0]
  rw [show strip grid7 7 7 0 1 3 4 = strip grid7 7 7 0 1 3 2+strip grid7 7 7 0 1 5 2 from partition_strip grid7 7 7 0 1 3 2 2, r1s3]
  rw [show strip grid7 7 7 0 1 5 2 = strip grid7 7 7 0 1 5 1+strip grid7 7 7 0 1 6 1 from partition_strip grid7 7 7 0 1 5 1 1, r1s5]
  rw [r1s6]
  norm_num
private theorem r2 : strip grid7 7 7 0 2 0 6=240105693334824049440464275/97361414542974365874159353856 := by
  rw [show strip grid7 7 7 0 2 0 6 = strip grid7 7 7 0 2 0 3+strip grid7 7 7 0 2 3 3 from partition_strip grid7 7 7 0 2 0 3 3, r2s0]
  rw [show strip grid7 7 7 0 2 3 3 = strip grid7 7 7 0 2 3 2+strip grid7 7 7 0 2 5 1 from partition_strip grid7 7 7 0 2 3 2 1, r2s3]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid7 7 7 0 3 0 5=90602467442933900347896227/39716194743637561836778291200 := by
  rw [show strip grid7 7 7 0 3 0 5 = strip grid7 7 7 0 3 0 3+strip grid7 7 7 0 3 3 2 from partition_strip grid7 7 7 0 3 0 3 2, r3s0]
  rw [r3s3]
  norm_num
private theorem r4 : strip grid7 7 7 0 4 0 4=400243425629580747371681/302525702148801740553584640 := by
  rw [show strip grid7 7 7 0 4 0 4 = strip grid7 7 7 0 4 0 3+strip grid7 7 7 0 4 3 1 from partition_strip grid7 7 7 0 4 0 3 1, r4s0]
  rw [r4s3]
  norm_num
private theorem r5 : strip grid7 7 7 0 5 0 3=45486540983405688599/95181837599836943155200 := r5s0
private theorem r6 : strip grid7 7 7 0 6 0 2=65414259796333845/660457155033351323648 := r6s0
private theorem r7 : strip grid7 7 7 0 7 0 0=0 := r7s0
private def totals : ℕ→ℚ
  | 0=>51598113110634098574452203/114189313352871169852409118720
  | 1=>24358770035446842654342953/15602790792143327864448614400
  | 2=>240105693334824049440464275/97361414542974365874159353856
  | 3=>90602467442933900347896227/39716194743637561836778291200
  | 4=>400243425629580747371681/302525702148801740553584640
  | 5=>45486540983405688599/95181837599836943155200
  | 6=>65414259796333845/660457155033351323648
  | _=>0
theorem measured : trial grid7 7 7 0=row7 7:=by
  have e:∀i,i<7→strip grid7 7 7 0 i 0 (0+(7-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
  rw [assemble _ _ _ _ totals _ e r7]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R7
