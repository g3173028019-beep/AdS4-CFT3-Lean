import AdS4CFT3.MellinOddKKTenTraceP3R3Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP3R3
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP3R3Data
private theorem r0 : strip grid3 3 3 6 0 0 10=253703742204646649856156211/205312987880935211799674880 := by
  rw [show strip grid3 3 3 6 0 0 10 = strip grid3 3 3 6 0 0 5+strip grid3 3 3 6 0 5 5 from partition_strip grid3 3 3 6 0 0 5 5, r0s0]
  rw [show strip grid3 3 3 6 0 5 5 = strip grid3 3 3 6 0 5 2+strip grid3 3 3 6 0 7 3 from partition_strip grid3 3 3 6 0 5 2 3, r0s5]
  rw [show strip grid3 3 3 6 0 7 3 = strip grid3 3 3 6 0 7 1+strip grid3 3 3 6 0 8 2 from partition_strip grid3 3 3 6 0 7 1 2, r0s7]
  rw [show strip grid3 3 3 6 0 8 2 = strip grid3 3 3 6 0 8 1+strip grid3 3 3 6 0 9 1 from partition_strip grid3 3 3 6 0 8 1 1, r0s8]
  rw [r0s9]
  norm_num
private theorem r1 : strip grid3 3 3 6 1 0 9=31131405316632629630136165439/16630352018355752155773665280 := by
  rw [show strip grid3 3 3 6 1 0 9 = strip grid3 3 3 6 1 0 5+strip grid3 3 3 6 1 5 4 from partition_strip grid3 3 3 6 1 0 5 4, r1s0]
  rw [show strip grid3 3 3 6 1 5 4 = strip grid3 3 3 6 1 5 2+strip grid3 3 3 6 1 7 2 from partition_strip grid3 3 3 6 1 5 2 2, r1s5]
  rw [show strip grid3 3 3 6 1 7 2 = strip grid3 3 3 6 1 7 1+strip grid3 3 3 6 1 8 1 from partition_strip grid3 3 3 6 1 7 1 1, r1s7]
  rw [r1s8]
  norm_num
private theorem r2 : strip grid3 3 3 6 2 0 8=109767794802721561464273517/103939700114723450973585408 := by
  rw [show strip grid3 3 3 6 2 0 8 = strip grid3 3 3 6 2 0 5+strip grid3 3 3 6 2 5 3 from partition_strip grid3 3 3 6 2 0 5 3, r2s0]
  rw [show strip grid3 3 3 6 2 5 3 = strip grid3 3 3 6 2 5 2+strip grid3 3 3 6 2 7 1 from partition_strip grid3 3 3 6 2 5 2 1, r2s5]
  rw [r2s7]
  norm_num
private theorem r3 : strip grid3 3 3 6 3 0 6=7323425833276834325275/34105147488527443820544 := by
  rw [show strip grid3 3 3 6 3 0 6 = strip grid3 3 3 6 3 0 5+strip grid3 3 3 6 3 5 1 from partition_strip grid3 3 3 6 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private def totals : ℕ→ℚ
  | 0=>253703742204646649856156211/205312987880935211799674880
  | 1=>31131405316632629630136165439/16630352018355752155773665280
  | 2=>109767794802721561464273517/103939700114723450973585408
  | _=>0
theorem measured : trial grid3 3 3 6=row3 3:=by
  have e:∀i,i<3→strip grid3 3 3 6 i 0 (6+(3-i)+1)=totals i:=by
    intro i hi;interval_cases i
    · exact r0
    · exact r1
    · exact r2
  rw [assemble _ _ _ _ totals _ e r3]
  decide +kernel
end AdS4CFT3.MellinOddKKTenTraceP3R3
