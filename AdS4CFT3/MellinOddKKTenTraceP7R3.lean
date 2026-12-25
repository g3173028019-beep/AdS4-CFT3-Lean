import AdS4CFT3.MellinOddKKTenTraceP7R3Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R3
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP7R3Data
private theorem r0 : strip grid7 7 3 4 0 0 8=193447235604556054217291425/20697338649508462070857728 := by
  rw [show strip grid7 7 3 4 0 0 8 = strip grid7 7 3 4 0 0 3+strip grid7 7 3 4 0 3 5 from partition_strip grid7 7 3 4 0 0 3 5, r0s0]
  rw [show strip grid7 7 3 4 0 3 5 = strip grid7 7 3 4 0 3 2+strip grid7 7 3 4 0 5 3 from partition_strip grid7 7 3 4 0 3 2 3, r0s3]
  rw [show strip grid7 7 3 4 0 5 3 = strip grid7 7 3 4 0 5 1+strip grid7 7 3 4 0 6 2 from partition_strip grid7 7 3 4 0 5 1 2, r0s5]
  rw [show strip grid7 7 3 4 0 6 2 = strip grid7 7 3 4 0 6 1+strip grid7 7 3 4 0 7 1 from partition_strip grid7 7 3 4 0 6 1 1, r0s6]
  rw [r0s7]
  norm_num
private theorem r1 : strip grid7 7 3 4 1 0 7=7332583681375819733950775/398025743259778116747264 := by
  rw [show strip grid7 7 3 4 1 0 7 = strip grid7 7 3 4 1 0 3+strip grid7 7 3 4 1 3 4 from partition_strip grid7 7 3 4 1 0 3 4, r1s0]
  rw [show strip grid7 7 3 4 1 3 4 = strip grid7 7 3 4 1 3 2+strip grid7 7 3 4 1 5 2 from partition_strip grid7 7 3 4 1 3 2 2, r1s3]
  rw [show strip grid7 7 3 4 1 5 2 = strip grid7 7 3 4 1 5 1+strip grid7 7 3 4 1 6 1 from partition_strip grid7 7 3 4 1 5 1 1, r1s5]
  rw [r1s6]
  norm_num
private theorem r2 : strip grid7 7 3 4 2 0 6=240567227255218398150281/19005820614791976189952 := by
  rw [show strip grid7 7 3 4 2 0 6 = strip grid7 7 3 4 2 0 3+strip grid7 7 3 4 2 3 3 from partition_strip grid7 7 3 4 2 0 3 3, r2s0]
  rw [show strip grid7 7 3 4 2 3 3 = strip grid7 7 3 4 2 3 2+strip grid7 7 3 4 2 5 1 from partition_strip grid7 7 3 4 2 3 2 1, r2s3]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid7 7 3 4 3 0 4=441254355617175839463/146927184665846480896 := by
  rw [show strip grid7 7 3 4 3 0 4 = strip grid7 7 3 4 3 0 3+strip grid7 7 3 4 3 3 1 from partition_strip grid7 7 3 4 3 0 3 1, r3s0]
  rw [r3s3]
  norm_num
private def totals : ℕ→ℚ
  | 0=>193447235604556054217291425/20697338649508462070857728
  | 1=>7332583681375819733950775/398025743259778116747264
  | 2=>240567227255218398150281/19005820614791976189952
  | _=>0
theorem measured : trial grid7 7 3 4=row7 3:=by
  have e:∀i,i<3→strip grid7 7 3 4 i 0 (4+(3-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
  rw [assemble _ _ _ _ totals _ e r3]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R3
