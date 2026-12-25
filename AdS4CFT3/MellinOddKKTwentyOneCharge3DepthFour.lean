import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFourAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=21, (3,4,J=10)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFour
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 4 5 0 0 10=8098412468744474825651094709/15569568247637586894808678400:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 4 5 1 0 9=129334611446792700196359991/138586266819631267964780544:=by
  exact MellinOddKKTwentyOneCharge3DepthFourAnalyticPart0.strip_1_0

private theorem trace_2:strip grid3 3 4 5 2 0 8=4815809233875000971717866897/6773674467111860314098892800:=by
  exact MellinOddKKTwentyOneCharge3DepthFourAnalyticPart1.strip_2_0

private theorem trace_3:strip grid3 3 4 5 3 0 7=3580518196051363106438807/13611151205499499532255232:=by
  exact MellinOddKKTwentyOneCharge3DepthFourAnalyticPart1.strip_3_0

private theorem trace_4:strip grid3 3 4 5 4 0 5=388611954368430425831255/9957282018837991618772992:=by
  exact MellinOddKKTwentyOneCharge3DepthFourAnalyticPart1.strip_4_0

private def totals : ℕ→ℚ
  | 0=>8098412468744474825651094709/15569568247637586894808678400
  | 1=>129334611446792700196359991/138586266819631267964780544
  | 2=>4815809233875000971717866897/6773674467111860314098892800
  | 3=>3580518196051363106438807/13611151205499499532255232
  | _=>0

theorem original : trial grid3 3 4 5=row3 4:=by
  have ancestry:∀i,i<4→strip grid3 3 4 5 i 0 (5+(4-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
  rw [assemble _ _ _ _ totals _ ancestry trace_4]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFour
