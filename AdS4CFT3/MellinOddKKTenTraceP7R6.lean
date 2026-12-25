import AdS4CFT3.MellinOddKKTenTraceP7R6Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R6
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP7R6Data
private theorem r0 : strip grid7 7 6 1 0 0 8=915327927821934340431035/28538079886402754533392384 := by
  rw [show strip grid7 7 6 1 0 0 8 = strip grid7 7 6 1 0 0 3+strip grid7 7 6 1 0 3 5 from partition_strip grid7 7 6 1 0 0 3 5, r0s0]
  rw [show strip grid7 7 6 1 0 3 5 = strip grid7 7 6 1 0 3 2+strip grid7 7 6 1 0 5 3 from partition_strip grid7 7 6 1 0 3 2 3, r0s3]
  rw [show strip grid7 7 6 1 0 5 3 = strip grid7 7 6 1 0 5 1+strip grid7 7 6 1 0 6 2 from partition_strip grid7 7 6 1 0 5 1 2, r0s5]
  rw [show strip grid7 7 6 1 0 6 2 = strip grid7 7 6 1 0 6 1+strip grid7 7 6 1 0 7 1 from partition_strip grid7 7 6 1 0 6 1 1, r0s6]
  rw [r0s7]
  norm_num
private theorem r1 : strip grid7 7 6 1 1 0 7=337075407703275072316315925/3328595368990576611082371072 := by
  rw [show strip grid7 7 6 1 1 0 7 = strip grid7 7 6 1 1 0 3+strip grid7 7 6 1 1 3 4 from partition_strip grid7 7 6 1 1 0 3 4, r1s0]
  rw [show strip grid7 7 6 1 1 3 4 = strip grid7 7 6 1 1 3 2+strip grid7 7 6 1 1 5 2 from partition_strip grid7 7 6 1 1 3 2 2, r1s3]
  rw [show strip grid7 7 6 1 1 5 2 = strip grid7 7 6 1 1 5 1+strip grid7 7 6 1 1 6 1 from partition_strip grid7 7 6 1 1 5 1 1, r1s5]
  rw [r1s6]
  norm_num
private theorem r2 : strip grid7 7 6 1 2 0 6=2041838203727314118547725137/14423913265625831981356941312 := by
  rw [show strip grid7 7 6 1 2 0 6 = strip grid7 7 6 1 2 0 3+strip grid7 7 6 1 2 3 3 from partition_strip grid7 7 6 1 2 0 3 3, r2s0]
  rw [show strip grid7 7 6 1 2 3 3 = strip grid7 7 6 1 2 3 2+strip grid7 7 6 1 2 5 1 from partition_strip grid7 7 6 1 2 3 2 1, r2s3]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid7 7 6 1 3 0 5=58702692309756102572784143/529549263248500824490377216 := by
  rw [show strip grid7 7 6 1 3 0 5 = strip grid7 7 6 1 3 0 3+strip grid7 7 6 1 3 3 2 from partition_strip grid7 7 6 1 3 0 3 2, r3s0]
  rw [r3s3]
  norm_num
private theorem r4 : strip grid7 7 6 1 4 0 4=586201961411206604248517/11524788653287685354422272 := by
  rw [show strip grid7 7 6 1 4 0 4 = strip grid7 7 6 1 4 0 3+strip grid7 7 6 1 4 3 1 from partition_strip grid7 7 6 1 4 0 3 1, r4s0]
  rw [r4s3]
  norm_num
private theorem r5 : strip grid7 7 6 1 5 0 3=28141448311879164575/2184017358879979470848 := r5s0
private theorem r6 : strip grid7 7 6 1 6 0 1=18938978765625/13560947994001408 := r6s0
private def totals : ℕ→ℚ
  | 0=>915327927821934340431035/28538079886402754533392384
  | 1=>337075407703275072316315925/3328595368990576611082371072
  | 2=>2041838203727314118547725137/14423913265625831981356941312
  | 3=>58702692309756102572784143/529549263248500824490377216
  | 4=>586201961411206604248517/11524788653287685354422272
  | 5=>28141448311879164575/2184017358879979470848
  | _=>0
theorem measured : trial grid7 7 6 1=row7 6:=by
  have e:∀i,i<6→strip grid7 7 6 1 i 0 (1+(6-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  rw [assemble _ _ _ _ totals _ e r6]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R6
