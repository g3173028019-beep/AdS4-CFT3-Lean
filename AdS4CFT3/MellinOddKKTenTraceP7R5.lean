import AdS4CFT3.MellinOddKKTenTraceP7R5Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP7R5
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP7R5Data
private theorem r0 : strip grid7 7 5 2 0 0 8=3337626324530541994182626342435/7673521857312942614081892777984 := by
  rw [show strip grid7 7 5 2 0 0 8 = strip grid7 7 5 2 0 0 3+strip grid7 7 5 2 0 3 5 from partition_strip grid7 7 5 2 0 0 3 5, r0s0]
  rw [show strip grid7 7 5 2 0 3 5 = strip grid7 7 5 2 0 3 2+strip grid7 7 5 2 0 5 3 from partition_strip grid7 7 5 2 0 3 2 3, r0s3]
  rw [show strip grid7 7 5 2 0 5 3 = strip grid7 7 5 2 0 5 1+strip grid7 7 5 2 0 6 2 from partition_strip grid7 7 5 2 0 5 1 2, r0s5]
  rw [show strip grid7 7 5 2 0 6 2 = strip grid7 7 5 2 0 6 1+strip grid7 7 5 2 0 7 1 from partition_strip grid7 7 5 2 0 6 1 1, r0s6]
  rw [r0s7]
  norm_num
private theorem r1 : strip grid7 7 5 2 1 0 7=19039301509474849218668583515/15533445055289357518384398336 := by
  rw [show strip grid7 7 5 2 1 0 7 = strip grid7 7 5 2 1 0 3+strip grid7 7 5 2 1 3 4 from partition_strip grid7 7 5 2 1 0 3 4, r1s0]
  rw [show strip grid7 7 5 2 1 3 4 = strip grid7 7 5 2 1 3 2+strip grid7 7 5 2 1 5 2 from partition_strip grid7 7 5 2 1 3 2 2, r1s3]
  rw [show strip grid7 7 5 2 1 5 2 = strip grid7 7 5 2 1 5 1+strip grid7 7 5 2 1 6 1 from partition_strip grid7 7 5 2 1 5 1 1, r1s5]
  rw [r1s6]
  norm_num
private theorem r2 : strip grid7 7 5 2 2 0 6=32789621903148237683494705231/22437198413195738637666353152 := by
  rw [show strip grid7 7 5 2 2 0 6 = strip grid7 7 5 2 2 0 3+strip grid7 7 5 2 2 3 3 from partition_strip grid7 7 5 2 2 0 3 3, r2s0]
  rw [show strip grid7 7 5 2 2 3 3 = strip grid7 7 5 2 2 3 2+strip grid7 7 5 2 2 5 1 from partition_strip grid7 7 5 2 2 3 2 1, r2s3]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid7 7 5 2 3 0 5=143008910582854132964078241/156903485406963207256408064 := by
  rw [show strip grid7 7 5 2 3 0 5 = strip grid7 7 5 2 3 0 3+strip grid7 7 5 2 3 3 2 from partition_strip grid7 7 5 2 3 0 3 2, r3s0]
  rw [r3s3]
  norm_num
private theorem r4 : strip grid7 7 5 2 4 0 4=167907551601679720690679/569125365594453597749248 := by
  rw [show strip grid7 7 5 2 4 0 4 = strip grid7 7 5 2 4 0 3+strip grid7 7 5 2 4 3 1 from partition_strip grid7 7 5 2 4 0 3 1, r4s0]
  rw [r4s3]
  norm_num
private theorem r5 : strip grid7 7 5 2 5 0 2=4264466280337002375/108186618396531490816 := r5s0
private def totals : ℕ→ℚ
  | 0=>3337626324530541994182626342435/7673521857312942614081892777984
  | 1=>19039301509474849218668583515/15533445055289357518384398336
  | 2=>32789621903148237683494705231/22437198413195738637666353152
  | 3=>143008910582854132964078241/156903485406963207256408064
  | 4=>167907551601679720690679/569125365594453597749248
  | _=>0
theorem measured : trial grid7 7 5 2=row7 5:=by
  have e:∀i,i<5→strip grid7 7 5 2 i 0 (2+(5-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  rw [assemble _ _ _ _ totals _ e r5]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP7R5
