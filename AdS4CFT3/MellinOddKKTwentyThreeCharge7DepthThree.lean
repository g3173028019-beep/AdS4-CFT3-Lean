import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthThreeAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (7,3,J=10)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthThree
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 3 5 0 0 9=133510991448258916974985421525/9702482284320226583242604544:=by
  exact MellinOddKKTwentyThreeCharge7DepthThreeAnalyticPart0.strip_0_0

private theorem trace_1:strip next7 7 3 5 1 0 8=2555396099338607530136332349/94133577256052094362714112:=by
  exact MellinOddKKTwentyThreeCharge7DepthThreeAnalyticPart0.strip_1_0

private theorem trace_2:strip next7 7 3 5 2 0 7=52818583635321105025104569225/2829890666260066086779092992:=by
  exact MellinOddKKTwentyThreeCharge7DepthThreeAnalyticPart0.strip_2_0

private theorem trace_3:strip next7 7 3 5 3 0 5=457352668317300338475/103217999859704397824:=by
  exact MellinOddKKTwentyThreeCharge7DepthThreeAnalyticPart0.strip_3_0

private def totals : ℕ→ℚ
  | 0=>133510991448258916974985421525/9702482284320226583242604544
  | 1=>2555396099338607530136332349/94133577256052094362714112
  | 2=>52818583635321105025104569225/2829890666260066086779092992
  | _=>0

theorem original : trial next7 7 3 5=row7 3:=by
  have ancestry:∀i,i<3→strip next7 7 3 5 i 0 (5+(3-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
  rw [assemble _ _ _ _ totals _ ancestry trace_3]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthThree
