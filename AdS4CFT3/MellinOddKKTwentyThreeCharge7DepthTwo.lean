import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthTwoAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (7,2,J=12)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthTwo
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 2 6 0 0 9=170317213249866700863857965165/6293502022261768594535743488:=by
  exact MellinOddKKTwentyThreeCharge7DepthTwoAnalyticPart0.strip_0_0

private theorem trace_1:strip next7 7 2 6 1 0 8=5004456860399938218274435/128984462422177726070784:=by
  exact MellinOddKKTwentyThreeCharge7DepthTwoAnalyticPart0.strip_1_0

private theorem trace_2:strip next7 7 2 6 2 0 6=35796194451538456750256705/2479709228629538453323776:=by
  exact MellinOddKKTwentyThreeCharge7DepthTwoAnalyticPart0.strip_2_0

private def totals : ℕ→ℚ
  | 0=>170317213249866700863857965165/6293502022261768594535743488
  | 1=>5004456860399938218274435/128984462422177726070784
  | _=>0

theorem original : trial next7 7 2 6=row7 2:=by
  have ancestry:∀i,i<2→strip next7 7 2 6 i 0 (6+(2-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
  rw [assemble _ _ _ _ totals _ ancestry trace_2]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthTwo
