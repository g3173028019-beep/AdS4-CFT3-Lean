import AdS4CFT3.MellinOddKKTenTraceP5R4Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R4
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP5R4Data
private theorem r0 : strip grid5 5 4 4 0 0 9=3879640635124823183283315979099/2622766753665712313619091292160 := by
  rw [show strip grid5 5 4 4 0 0 9 = strip grid5 5 4 4 0 0 5+strip grid5 5 4 4 0 5 4 from partition_strip grid5 5 4 4 0 0 5 4, r0s0]
  rw [show strip grid5 5 4 4 0 5 4 = strip grid5 5 4 4 0 5 2+strip grid5 5 4 4 0 7 2 from partition_strip grid5 5 4 4 0 5 2 2, r0s5]
  rw [show strip grid5 5 4 4 0 7 2 = strip grid5 5 4 4 0 7 1+strip grid5 5 4 4 0 8 1 from partition_strip grid5 5 4 4 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip grid5 5 4 4 1 0 8=65528985819488198863804407497/20490365263013377450149150720 := by
  rw [show strip grid5 5 4 4 1 0 8 = strip grid5 5 4 4 1 0 5+strip grid5 5 4 4 1 5 3 from partition_strip grid5 5 4 4 1 0 5 3, r1s0]
  rw [show strip grid5 5 4 4 1 5 3 = strip grid5 5 4 4 1 5 2+strip grid5 5 4 4 1 7 1 from partition_strip grid5 5 4 4 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip grid5 5 4 4 2 0 7=5209188228910544388197134633/1862760478455761586377195520 := by
  rw [show strip grid5 5 4 4 2 0 7 = strip grid5 5 4 4 2 0 5+strip grid5 5 4 4 2 5 2 from partition_strip grid5 5 4 4 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid5 5 4 4 3 0 6=873800135018666553686968123/758902417148643609264783360 := by
  rw [show strip grid5 5 4 4 3 0 6 = strip grid5 5 4 4 3 0 5+strip grid5 5 4 4 3 5 1 from partition_strip grid5 5 4 4 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid5 5 4 4 4 0 4=67030524456081912862871/360181498409417944596480 := r4s0
private def totals : ℕ→ℚ
  | 0=>3879640635124823183283315979099/2622766753665712313619091292160
  | 1=>65528985819488198863804407497/20490365263013377450149150720
  | 2=>5209188228910544388197134633/1862760478455761586377195520
  | 3=>873800135018666553686968123/758902417148643609264783360
  | _=>0
theorem measured : trial grid5 5 4 4=row5 4:=by
  have e:∀i,i<4→strip grid5 5 4 4 i 0 (4+(4-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
  rw [assemble _ _ _ _ totals _ e r4]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R4
