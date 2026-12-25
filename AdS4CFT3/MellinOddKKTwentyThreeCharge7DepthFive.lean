import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=23, (7,5,J=6)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFive
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 5 3 0 0 9=20831141122880313104062168088555/18123630501967413243335732625408:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next7 7 5 3 1 0 8=282984764808933286701163086353441/87316276507454339107568914268160:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next7 7 5 3 2 0 7=289507970371346415503786662319663/74885834365768131109616395223040:=by
  exact MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1.strip_2_0

private theorem trace_3:strip next7 7 5 3 3 0 6=66482189311289504354967158683/27561955968262101991025541120:=by
  exact MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1.strip_3_0

private theorem trace_4:strip next7 7 5 3 4 0 5=813515932235944236858799183/1041585545312230598498058240:=by
  exact MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1.strip_4_0

private theorem trace_5:strip next7 7 5 3 5 0 3=2175706909423048416399/20842812446347613962240:=by
  exact MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1.strip_5_0

private def totals : ℕ→ℚ
  | 0=>20831141122880313104062168088555/18123630501967413243335732625408
  | 1=>282984764808933286701163086353441/87316276507454339107568914268160
  | 2=>289507970371346415503786662319663/74885834365768131109616395223040
  | 3=>66482189311289504354967158683/27561955968262101991025541120
  | 4=>813515932235944236858799183/1041585545312230598498058240
  | _=>0

theorem original : trial next7 7 5 3=row7 5:=by
  have ancestry:∀i,i<5→strip next7 7 5 3 i 0 (3+(5-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFive
