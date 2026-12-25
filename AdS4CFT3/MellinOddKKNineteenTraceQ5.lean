import AdS4CFT3.MellinOddKKNineteenTraceQ5Data
import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ5
open MellinOddKKNineteenTraceQ5Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
private theorem r0 : strip at3 3 5 3 0 0 9 = 225358922951357792275731/2275969903020730841300992 := by
  rw [show strip at3 3 5 3 0 0 9 = strip at3 3 5 3 0 0 5 + strip at3 3 5 3 0 5 4 from partition_strip at3 3 5 3 0 0 5 4, r0s0]
  rw [show strip at3 3 5 3 0 5 4 = strip at3 3 5 3 0 5 2 + strip at3 3 5 3 0 7 2 from partition_strip at3 3 5 3 0 5 2 2, r0s5]
  rw [show strip at3 3 5 3 0 7 2 = strip at3 3 5 3 0 7 1 + strip at3 3 5 3 0 8 1 from partition_strip at3 3 5 3 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip at3 3 5 3 1 0 8 = 66993379151374734463921/336222826582607965192192 := by
  rw [show strip at3 3 5 3 1 0 8 = strip at3 3 5 3 1 0 5 + strip at3 3 5 3 1 5 3 from partition_strip at3 3 5 3 1 0 5 3, r1s0]
  rw [show strip at3 3 5 3 1 5 3 = strip at3 3 5 3 1 5 2 + strip at3 3 5 3 1 7 1 from partition_strip at3 3 5 3 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip at3 3 5 3 2 0 7 = 194300436485673761283783487/1057757012428884658494636032 := by
  rw [show strip at3 3 5 3 2 0 7 = strip at3 3 5 3 2 0 5 + strip at3 3 5 3 2 5 2 from partition_strip at3 3 5 3 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip at3 3 5 3 3 0 6 = 28221978130568543403665019/302216289265395616712753152 := by
  rw [show strip at3 3 5 3 3 0 6 = strip at3 3 5 3 3 0 5 + strip at3 3 5 3 3 5 1 from partition_strip at3 3 5 3 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip at3 3 5 3 4 0 5 = 241518107858756776299531/9444259039543613022273536 := r4s0
private theorem r5 : strip at3 3 5 3 5 0 3 = 17776521317504270895/5983059258500863492096 := r5s0
private def totals : ℕ→ℚ
  | 0 => 225358922951357792275731/2275969903020730841300992
  | 1 => 66993379151374734463921/336222826582607965192192
  | 2 => 194300436485673761283783487/1057757012428884658494636032
  | 3 => 28221978130568543403665019/302216289265395616712753152
  | 4 => 241518107858756776299531/9444259039543613022273536
  | _ => 0
theorem measured : trial at3 3 5 3=at3 5 3:=by
  have e : ∀i,i<5→strip at3 3 5 3 i 0 (3+(5-i)+1)=totals i:=by
    intro i hi; interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  rw [assemble _ _ _ _ totals _ e r5]
  decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ5
