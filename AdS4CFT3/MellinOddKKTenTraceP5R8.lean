import AdS4CFT3.MellinOddKKTenTraceP5R8Data
/-! Assemble all descendant traces without feeding the new primary back into the equation. -/
namespace AdS4CFT3.MellinOddKKTenTraceP5R8
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip partition_strip assemble)
open MellinOddKKHigherRowCertificate (trial)
open MellinOddKKTenTraceP5R8Data
private theorem r0 : strip grid5 5 8 0 0 0 9=17245431682274056335875833133677/355174440252770486708933322866688000 := by
  rw [show strip grid5 5 8 0 0 0 9 = strip grid5 5 8 0 0 0 5+strip grid5 5 8 0 0 5 4 from partition_strip grid5 5 8 0 0 0 5 4, r0s0]
  rw [show strip grid5 5 8 0 0 5 4 = strip grid5 5 8 0 0 5 2+strip grid5 5 8 0 0 7 2 from partition_strip grid5 5 8 0 0 5 2 2, r0s5]
  rw [show strip grid5 5 8 0 0 7 2 = strip grid5 5 8 0 0 7 1+strip grid5 5 8 0 0 8 1 from partition_strip grid5 5 8 0 0 7 1 1, r0s7]
  rw [r0s8]
  norm_num
private theorem r1 : strip grid5 5 8 0 1 0 8=213590760115914815747205407983/1387400157237384713706770792448000 := by
  rw [show strip grid5 5 8 0 1 0 8 = strip grid5 5 8 0 1 0 5+strip grid5 5 8 0 1 5 3 from partition_strip grid5 5 8 0 1 0 5 3, r1s0]
  rw [show strip grid5 5 8 0 1 5 3 = strip grid5 5 8 0 1 5 2+strip grid5 5 8 0 1 7 1 from partition_strip grid5 5 8 0 1 5 2 1, r1s5]
  rw [r1s7]
  norm_num
private theorem r2 : strip grid5 5 8 0 2 0 7=17218073244071260254265119091/73021060907230774405619515392000 := by
  rw [show strip grid5 5 8 0 2 0 7 = strip grid5 5 8 0 2 0 5+strip grid5 5 8 0 2 5 2 from partition_strip grid5 5 8 0 2 0 5 2, r2s0]
  rw [r2s5]
  norm_num
private theorem r3 : strip grid5 5 8 0 3 0 6=16289324583310130369897629003/73021060907230774405619515392000 := by
  rw [show strip grid5 5 8 0 3 0 6 = strip grid5 5 8 0 3 0 5+strip grid5 5 8 0 3 5 1 from partition_strip grid5 5 8 0 3 0 5 1, r3s0]
  rw [r3s5]
  norm_num
private theorem r4 : strip grid5 5 8 0 4 0 5=41040172728809853412107002233/292084243628923097622478061568000 := r4s0
private theorem r5 : strip grid5 5 8 0 5 0 4=47439784786920984630949/794652766012981530486374400 := r5s0
private theorem r6 : strip grid5 5 8 0 6 0 3=201644246314953418794377/12165054689581445651890176000 := r6s0
private theorem r7 : strip grid5 5 8 0 7 0 2=3760658566744684927/1376137408323692947046400 := r7s0
private theorem r8 : strip grid5 5 8 0 8 0 0=0 := r8s0
private def totals : ℕ→ℚ
  | 0=>17245431682274056335875833133677/355174440252770486708933322866688000
  | 1=>213590760115914815747205407983/1387400157237384713706770792448000
  | 2=>17218073244071260254265119091/73021060907230774405619515392000
  | 3=>16289324583310130369897629003/73021060907230774405619515392000
  | 4=>41040172728809853412107002233/292084243628923097622478061568000
  | 5=>47439784786920984630949/794652766012981530486374400
  | 6=>201644246314953418794377/12165054689581445651890176000
  | 7=>3760658566744684927/1376137408323692947046400
  | _=>0
theorem measured : trial grid5 5 8 0=row5 8:=by
  have e:∀i,i<8→strip grid5 5 8 0 i 0 (0+(8-i)+1)=totals i:=by
    intro i hi;interval_cases i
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
end AdS4CFT3.MellinOddKKTenTraceP5R8
