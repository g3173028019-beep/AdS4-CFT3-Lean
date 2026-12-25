import AdS4CFT3.MellinOddKKTenTraceP5R5Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R5
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP5R5Data
private theorem r0 : strip grid5 5 5 3 0 0 9=72163321749110872799030037481/197984827995869517180661923840 := by
  rw [show strip grid5 5 5 3 0 0 9 = strip grid5 5 5 3 0 0 5+strip grid5 5 5 3 0 5 4 from partition_strip grid5 5 5 3 0 0 5 4, r0s0]
  rw [show strip grid5 5 5 3 0 5 4 = strip grid5 5 5 3 0 5 2+strip grid5 5 5 3 0 7 2 from partition_strip grid5 5 5 3 0 5 2 2, r0s5]
  rw [show strip grid5 5 5 3 0 7 2 = strip grid5 5 5 3 0 7 1+strip grid5 5 5 3 0 8 1 from partition_strip grid5 5 5 3 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip grid5 5 5 3 1 0 8=6789317354005900685879152352407/7520329950905606191659205263360 := by
  rw [show strip grid5 5 5 3 1 0 8 = strip grid5 5 5 3 1 0 5+strip grid5 5 5 3 1 5 3 from partition_strip grid5 5 5 3 1 0 5 3, r1s0]
  rw [show strip grid5 5 5 3 1 5 3 = strip grid5 5 5 3 1 5 2+strip grid5 5 5 3 1 7 1 from partition_strip grid5 5 5 3 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip grid5 5 5 3 2 0 7=66140618182027591718318804011/68057284623580146530852536320 := by
  rw [show strip grid5 5 5 3 2 0 7 = strip grid5 5 5 3 2 0 5+strip grid5 5 5 3 2 5 2 from partition_strip grid5 5 5 3 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid5 5 5 3 3 0 6=18059070428274447425653909139/32387295223538355691900108800 := by
  rw [show strip grid5 5 5 3 3 0 6 = strip grid5 5 5 3 3 0 5+strip grid5 5 5 3 3 5 1 from partition_strip grid5 5 5 3 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid5 5 5 3 4 0 5=27553646302633976082370561/163677933197643450050150400 := r4s0
private theorem r5 : strip grid5 5 5 3 5 0 3=11145723446249069038781/525767779602895384608768 := r5s0
private def totals : ℕ→ℚ
  | 0=>72163321749110872799030037481/197984827995869517180661923840
  | 1=>6789317354005900685879152352407/7520329950905606191659205263360
  | 2=>66140618182027591718318804011/68057284623580146530852536320
  | 3=>18059070428274447425653909139/32387295223538355691900108800
  | 4=>27553646302633976082370561/163677933197643450050150400
  | _=>0
theorem measured : trial grid5 5 5 3=row5 5:=by
  have e:∀i,i<5→strip grid5 5 5 3 i 0 (3+(5-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  rw [assemble _ _ _ _ totals _ e r5]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP5R5
