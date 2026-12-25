import AdS4CFT3.MellinOddKKNineteenTraceQ8Data
import AdS4CFT3.MellinOddKKIndividualTraceStrips
import AdS4CFT3.MellinOddKKNineteenIntegerChargeGrid
/-! Exact ancestor traces for twist 19, charge 3; the current radial primary is withheld from every strip. -/
namespace AdS4CFT3.MellinOddKKNineteenTraceQ8
open MellinOddKKNineteenTraceQ8Data
open MellinOddKKNineteenIntegerChargeGrid (at3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
set_option maxHeartbeats 650000000
set_option maxRecDepth 220000
private theorem r0 : strip at3 3 8 0 0 0 9 = 3230233680312854429797524809/180415029612264431509208825856000 := by
  rw [show strip at3 3 8 0 0 0 9 = strip at3 3 8 0 0 0 5 + strip at3 3 8 0 0 5 4 from partition_strip at3 3 8 0 0 0 5 4, r0s0]
  rw [show strip at3 3 8 0 0 5 4 = strip at3 3 8 0 0 5 2 + strip at3 3 8 0 0 7 2 from partition_strip at3 3 8 0 0 5 2 2, r0s5]
  rw [show strip at3 3 8 0 0 7 2 = strip at3 3 8 0 0 7 1 + strip at3 3 8 0 0 8 1 from partition_strip at3 3 8 0 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip at3 3 8 0 1 0 8 = 274235631763312328226199/6192735570215026253176504320 := by
  rw [show strip at3 3 8 0 1 0 8 = strip at3 3 8 0 1 0 5 + strip at3 3 8 0 1 5 3 from partition_strip at3 3 8 0 1 0 5 3, r1s0]
  rw [show strip at3 3 8 0 1 5 3 = strip at3 3 8 0 1 5 2 + strip at3 3 8 0 1 7 1 from partition_strip at3 3 8 0 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip at3 3 8 0 2 0 7 = 1298836878194934772217104181/23145349193678660621247184896000 := by
  rw [show strip at3 3 8 0 2 0 7 = strip at3 3 8 0 2 0 5 + strip at3 3 8 0 2 5 2 from partition_strip at3 3 8 0 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip at3 3 8 0 3 0 6 = 4782997664719935993572369/104730086849224708693426176000 := by
  rw [show strip at3 3 8 0 3 0 6 = strip at3 3 8 0 3 0 5 + strip at3 3 8 0 3 5 1 from partition_strip at3 3 8 0 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip at3 3 8 0 4 0 5 = 1471693090610669836985987/57863372984196651553117962240 := r4s0
private theorem r5 : strip at3 3 8 0 5 0 4 = 271227661271473349848657/27818929319325313246691328000 := r5s0
private theorem r6 : strip at3 3 8 0 6 0 3 = 1121231352565261644259/452057601439036340258734080 := r6s0
private theorem r7 : strip at3 3 8 0 7 0 2 = 1833803589064890429/4836038437519954542592000 := r7s0
private theorem r8 : strip at3 3 8 0 8 0 0 = 0 := r8s0
private def totals : ℕ→ℚ
  | 0 => 3230233680312854429797524809/180415029612264431509208825856000
  | 1 => 274235631763312328226199/6192735570215026253176504320
  | 2 => 1298836878194934772217104181/23145349193678660621247184896000
  | 3 => 4782997664719935993572369/104730086849224708693426176000
  | 4 => 1471693090610669836985987/57863372984196651553117962240
  | 5 => 271227661271473349848657/27818929319325313246691328000
  | 6 => 1121231352565261644259/452057601439036340258734080
  | 7 => 1833803589064890429/4836038437519954542592000
  | _ => 0
theorem measured : trial at3 3 8 0=at3 8 0:=by
  have e : ∀i,i<8→strip at3 3 8 0 i 0 (0+(8-i)+1)=totals i:=by
    intro i hi; interval_cases i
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
end AdS4CFT3.MellinOddKKNineteenTraceQ8
