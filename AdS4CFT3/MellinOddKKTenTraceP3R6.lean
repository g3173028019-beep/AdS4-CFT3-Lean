import AdS4CFT3.MellinOddKKTenTraceP3R6Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R6
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R6Data
private theorem r0 : strip grid3 3 6 3 0 0 10=12829052477742103414503402812807/341283476341192688710434842214400 := by
  rw [show strip grid3 3 6 3 0 0 10 = strip grid3 3 6 3 0 0 5+strip grid3 3 6 3 0 5 5 from partition_strip grid3 3 6 3 0 0 5 5, r0s0]
  rw [show strip grid3 3 6 3 0 5 5 = strip grid3 3 6 3 0 5 2+strip grid3 3 6 3 0 7 3 from partition_strip grid3 3 6 3 0 5 2 3, r0s5]
  rw [show strip grid3 3 6 3 0 7 3 = strip grid3 3 6 3 0 7 1+strip grid3 3 6 3 0 8 2 from partition_strip grid3 3 6 3 0 7 1 2, r0s7]
  rw [show strip grid3 3 6 3 0 8 2 = strip grid3 3 6 3 0 8 1+strip grid3 3 6 3 0 9 1 from partition_strip grid3 3 6 3 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 6 3 1 0 9=67128114350052630723004468910177/813057693636370817221918300569600 := by
  rw [show strip grid3 3 6 3 1 0 9 = strip grid3 3 6 3 1 0 5+strip grid3 3 6 3 1 5 4 from partition_strip grid3 3 6 3 1 0 5 4, r1s0]
  rw [show strip grid3 3 6 3 1 5 4 = strip grid3 3 6 3 1 5 2+strip grid3 3 6 3 1 7 2 from partition_strip grid3 3 6 3 1 5 2 2, r1s5]
  rw [show strip grid3 3 6 3 1 7 2 = strip grid3 3 6 3 1 7 1+strip grid3 3 6 3 1 8 1 from partition_strip grid3 3 6 3 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 6 3 2 0 8=9801195380004717170367012376477/112303593933523719128777465266176 := by
  rw [show strip grid3 3 6 3 2 0 8 = strip grid3 3 6 3 2 0 5+strip grid3 3 6 3 2 5 3 from partition_strip grid3 3 6 3 2 0 5 3, r2s0]
  rw [show strip grid3 3 6 3 2 5 3 = strip grid3 3 6 3 2 5 2+strip grid3 3 6 3 2 7 1 from partition_strip grid3 3 6 3 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 6 3 3 0 7=7935072993619238183674628581/145188873863637645932485410816 := by
  rw [show strip grid3 3 6 3 3 0 7 = strip grid3 3 6 3 3 0 5+strip grid3 3 6 3 3 5 2 from partition_strip grid3 3 6 3 3 0 5 2, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid3 3 6 3 4 0 6=1239925663899304891160471473207/59419890970118369909406066278400 := by
  rw [show strip grid3 3 6 3 4 0 6 = strip grid3 3 6 3 4 0 5+strip grid3 3 6 3 4 5 1 from partition_strip grid3 3 6 3 4 0 5 1, r4s0]
  rw [r4s5]
  norm_num
private theorem r5 : strip grid3 3 6 3 5 0 5=87004947510983701389606703/19204877495190164805884313600 := r5s0
private theorem r6 : strip grid3 3 6 3 6 0 3=53280361603815002823775/123380172280146116921524224 := r6s0
private def totals : ℕ→ℚ
  | 0=>12829052477742103414503402812807/341283476341192688710434842214400
  | 1=>67128114350052630723004468910177/813057693636370817221918300569600
  | 2=>9801195380004717170367012376477/112303593933523719128777465266176
  | 3=>7935072993619238183674628581/145188873863637645932485410816
  | 4=>1239925663899304891160471473207/59419890970118369909406066278400
  | 5=>87004947510983701389606703/19204877495190164805884313600
  | _=>0
theorem measured : trial grid3 3 6 3=row3 6:=by
  have e:∀i,i<6→strip grid3 3 6 3 i 0 (3+(6-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  rw [assemble _ _ _ _ totals _ e r6]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R6
