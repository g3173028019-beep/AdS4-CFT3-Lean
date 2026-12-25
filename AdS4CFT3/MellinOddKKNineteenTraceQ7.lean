import AdS4CFT3.MellinOddKKNineteenTraceQ7Data
import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ7
open MellinOddKKNineteenTraceQ7Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
private theorem r0 : strip at3 3 7 1 0 0 9 = 26555984695232801069877456293/22174756984116113237335867392000 := by
  rw [show strip at3 3 7 1 0 0 9 = strip at3 3 7 1 0 0 5 + strip at3 3 7 1 0 5 4 from partition_strip at3 3 7 1 0 0 5 4, r0s0]
  rw [show strip at3 3 7 1 0 5 4 = strip at3 3 7 1 0 5 2 + strip at3 3 7 1 0 7 2 from partition_strip at3 3 7 1 0 5 2 2, r0s5]
  rw [show strip at3 3 7 1 0 7 2 = strip at3 3 7 1 0 7 1 + strip at3 3 7 1 0 8 1 from partition_strip at3 3 7 1 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip at3 3 7 1 1 0 8 = 1277915456477920094897888339/455166064410804429608473067520 := by
  rw [show strip at3 3 7 1 1 0 8 = strip at3 3 7 1 1 0 5 + strip at3 3 7 1 1 5 3 from partition_strip at3 3 7 1 1 0 5 3, r1s0]
  rw [show strip at3 3 7 1 1 5 3 = strip at3 3 7 1 1 5 2 + strip at3 3 7 1 1 7 1 from partition_strip at3 3 7 1 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip at3 3 7 1 2 0 7 = 971472930526365758860235295553/295857941867022879245507493888000 := by
  rw [show strip at3 3 7 1 2 0 7 = strip at3 3 7 1 2 0 5 + strip at3 3 7 1 2 5 2 from partition_strip at3 3 7 1 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip at3 3 7 1 3 0 6 = 912331799642498001591428347/382492491101516327402078208000 := by
  rw [show strip at3 3 7 1 3 0 6 = strip at3 3 7 1 3 0 5 + strip at3 3 7 1 3 5 1 from partition_strip at3 3 7 1 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip at3 3 7 1 4 0 5 = 3521163572189985177185131/3107751490199820160141885440 := r4s0
private theorem r5 : strip at3 3 7 1 5 0 4 = 5020746629057967067757483/14514223992691467780882432000 := r5s0
private theorem r6 : strip at3 3 7 1 6 0 3 = 7320941756604551258309/117928069940618175719669760 := r6s0
private theorem r7 : strip at3 3 7 1 7 0 1 = 140062563711231/28090535130431488000 := r7s0
private def totals : ℕ→ℚ
  | 0 => 26555984695232801069877456293/22174756984116113237335867392000
  | 1 => 1277915456477920094897888339/455166064410804429608473067520
  | 2 => 971472930526365758860235295553/295857941867022879245507493888000
  | 3 => 912331799642498001591428347/382492491101516327402078208000
  | 4 => 3521163572189985177185131/3107751490199820160141885440
  | 5 => 5020746629057967067757483/14514223992691467780882432000
  | 6 => 7320941756604551258309/117928069940618175719669760
  | _ => 0
theorem measured : trial at3 3 7 1=at3 7 1:=by
  have e : ∀i,i<7→strip at3 3 7 1 i 0 (1+(7-i)+1)=totals i:=by
    intro i hi; interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
  rw [assemble _ _ _ _ totals _ e r7]
  decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ7
