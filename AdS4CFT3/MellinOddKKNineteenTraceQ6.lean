import AdS4CFT3.MellinOddKKNineteenTraceQ6Data
import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ6
open MellinOddKKNineteenTraceQ6Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
private theorem r0 : strip at3 3 6 2 0 0 9 = 7125357124172140257328563875/448163509573715130691419635712 := by
  rw [show strip at3 3 6 2 0 0 9 = strip at3 3 6 2 0 0 5 + strip at3 3 6 2 0 5 4 from partition_strip at3 3 6 2 0 0 5 4, r0s0]
  rw [show strip at3 3 6 2 0 5 4 = strip at3 3 6 2 0 5 2 + strip at3 3 6 2 0 7 2 from partition_strip at3 3 6 2 0 5 2 2, r0s5]
  rw [show strip at3 3 6 2 0 7 2 = strip at3 3 6 2 0 7 1 + strip at3 3 6 2 0 8 1 from partition_strip at3 3 6 2 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip at3 3 6 2 1 0 8 = 47549439097271616203403175/1363580657932196138006347776 := by
  rw [show strip at3 3 6 2 1 0 8 = strip at3 3 6 2 1 0 5 + strip at3 3 6 2 1 5 3 from partition_strip at3 3 6 2 1 0 5 3, r1s0]
  rw [show strip at3 3 6 2 1 5 3 = strip at3 3 6 2 1 5 2 + strip at3 3 6 2 1 7 1 from partition_strip at3 3 6 2 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip at3 3 6 2 2 0 7 = 2091778054639220113138773765785/56804724838468392815137438826496 := by
  rw [show strip at3 3 6 2 2 0 7 = strip at3 3 6 2 2 0 5 + strip at3 3 6 2 2 5 2 from partition_strip at3 3 6 2 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip at3 3 6 2 3 0 6 = 60436424241994806836535875/2622805653267540530757107712 := by
  rw [show strip at3 3 6 2 3 0 6 = strip at3 3 6 2 3 0 5 + strip at3 3 6 2 3 5 1 from partition_strip at3 3 6 2 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip at3 3 6 2 4 0 5 = 131161320116493000379371005/14917207152959136768681050112 := r4s0
private theorem r5 : strip at3 3 6 2 5 0 4 = 156383968958550289125925/81962676664610641586159616 := r5s0
private theorem r6 : strip at3 3 6 2 6 0 2 = 59403066319332031625/326774273756655935029248 := r6s0
private def totals : ℕ→ℚ
  | 0 => 7125357124172140257328563875/448163509573715130691419635712
  | 1 => 47549439097271616203403175/1363580657932196138006347776
  | 2 => 2091778054639220113138773765785/56804724838468392815137438826496
  | 3 => 60436424241994806836535875/2622805653267540530757107712
  | 4 => 131161320116493000379371005/14917207152959136768681050112
  | 5 => 156383968958550289125925/81962676664610641586159616
  | _ => 0
theorem measured : trial at3 3 6 2=at3 6 2:=by
  have e : ∀i,i<6→strip at3 3 6 2 i 0 (2+(6-i)+1)=totals i:=by
    intro i hi; interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  rw [assemble _ _ _ _ totals _ e r6]
  decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ6
