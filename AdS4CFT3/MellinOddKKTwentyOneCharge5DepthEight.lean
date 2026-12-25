import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=21, (5,8,J=0)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEight
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid5 5 8 0 0 0 9=17245431682274056335875833133677/355174440252770486708933322866688000:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid5 5 8 0 1 0 8=213590760115914815747205407983/1387400157237384713706770792448000:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge5DepthEightAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid5 5 8 0 2 0 7=17218073244071260254265119091/73021060907230774405619515392000:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip grid5 5 8 0 3 0 6=16289324583310130369897629003/73021060907230774405619515392000:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip grid5 5 8 0 4 0 5=41040172728809853412107002233/292084243628923097622478061568000:=by
  rw [show 5=3+2 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2.strip_4_0]
  rw [MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3.strip_4_3]
  norm_num

private theorem trace_5:strip grid5 5 8 0 5 0 4=47439784786920984630949/794652766012981530486374400:=by
  exact MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3.strip_5_0

private theorem trace_6:strip grid5 5 8 0 6 0 3=201644246314953418794377/12165054689581445651890176000:=by
  exact MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3.strip_6_0

private theorem trace_7:strip grid5 5 8 0 7 0 2=3760658566744684927/1376137408323692947046400:=by
  exact MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3.strip_7_0

private theorem trace_8:strip grid5 5 8 0 8 0 0=0:=by
  rfl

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

theorem original : trial grid5 5 8 0=row5 8:=by
  have ancestry:∀i,i<8→strip grid5 5 8 0 i 0 (0+(8-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
    · exact trace_5
    · exact trace_6
    · exact trace_7
  rw [assemble _ _ _ _ totals _ ancestry trace_8]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEight
