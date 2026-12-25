import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=21, (5,5,J=6)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFive
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid5 5 5 3 0 0 9=72163321749110872799030037481/197984827995869517180661923840:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid5 5 5 3 1 0 8=6789317354005900685879152352407/7520329950905606191659205263360:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid5 5 5 3 2 0 7=66140618182027591718318804011/68057284623580146530852536320:=by
  exact MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1.strip_2_0

private theorem trace_3:strip grid5 5 5 3 3 0 6=18059070428274447425653909139/32387295223538355691900108800:=by
  exact MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1.strip_3_0

private theorem trace_4:strip grid5 5 5 3 4 0 5=27553646302633976082370561/163677933197643450050150400:=by
  exact MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1.strip_4_0

private theorem trace_5:strip grid5 5 5 3 5 0 3=11145723446249069038781/525767779602895384608768:=by
  exact MellinOddKKTwentyOneCharge5DepthFiveAnalyticPart1.strip_5_0

private def totals : ℕ→ℚ
  | 0=>72163321749110872799030037481/197984827995869517180661923840
  | 1=>6789317354005900685879152352407/7520329950905606191659205263360
  | 2=>66140618182027591718318804011/68057284623580146530852536320
  | 3=>18059070428274447425653909139/32387295223538355691900108800
  | 4=>27553646302633976082370561/163677933197643450050150400
  | _=>0

theorem original : trial grid5 5 5 3=row5 5:=by
  have ancestry:∀i,i<5→strip grid5 5 5 3 i 0 (3+(5-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
  rw [assemble _ _ _ _ totals _ ancestry trace_5]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFive
