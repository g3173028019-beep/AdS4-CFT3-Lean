import AdS4CFT3.MellinOddKKNineteenTraceQ4Data
import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ4
open MellinOddKKNineteenTraceQ4Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
private theorem r0 : strip at3 3 4 4 0 0 9 = 436006332151911294993743451/1142693854757994518942842880 := by
  rw [show strip at3 3 4 4 0 0 9 = strip at3 3 4 4 0 0 5 + strip at3 3 4 4 0 5 4 from partition_strip at3 3 4 4 0 0 5 4, r0s0]
  rw [show strip at3 3 4 4 0 5 4 = strip at3 3 4 4 0 5 2 + strip at3 3 4 4 0 7 2 from partition_strip at3 3 4 4 0 5 2 2, r0s5]
  rw [show strip at3 3 4 4 0 7 2 = strip at3 3 4 4 0 7 1 + strip at3 3 4 4 0 8 1 from partition_strip at3 3 4 4 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip at3 3 4 4 1 0 8 = 3548499721288398363176013/5194062976172702358831104 := by
  rw [show strip at3 3 4 4 1 0 8 = strip at3 3 4 4 1 0 5 + strip at3 3 4 4 1 5 3 from partition_strip at3 3 4 4 1 0 5 3, r1s0]
  rw [show strip at3 3 4 4 1 5 3 = strip at3 3 4 4 1 5 2 + strip at3 3 4 4 1 7 1 from partition_strip at3 3 4 4 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip at3 3 4 4 2 0 7 = 10615524845719156874608784769/20425652653799152026103316480 := by
  rw [show strip at3 3 4 4 2 0 7 = strip at3 3 4 4 2 0 5 + strip at3 3 4 4 2 5 2 from partition_strip at3 3 4 4 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip at3 3 4 4 3 0 6 = 8623373426295827447624445/44891544294064070387040256 := by
  rw [show strip at3 3 4 4 3 0 6 = strip at3 3 4 4 3 0 5 + strip at3 3 4 4 3 5 1 from partition_strip at3 3 4 4 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip at3 3 4 4 4 0 4 = 6333279894884267295525/222404754505652787740672 := r4s0
private def totals : ℕ→ℚ
  | 0 => 436006332151911294993743451/1142693854757994518942842880
  | 1 => 3548499721288398363176013/5194062976172702358831104
  | 2 => 10615524845719156874608784769/20425652653799152026103316480
  | 3 => 8623373426295827447624445/44891544294064070387040256
  | _ => 0
theorem measured : trial at3 3 4 4=at3 4 4:=by
  have e : ∀i,i<4→strip at3 3 4 4 i 0 (4+(4-i)+1)=totals i:=by
    intro i hi; interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  rw [assemble _ _ _ _ totals _ e r4]
  decide +kernel
end AdS4CFT3.MellinOddKKNineteenTraceQ4
