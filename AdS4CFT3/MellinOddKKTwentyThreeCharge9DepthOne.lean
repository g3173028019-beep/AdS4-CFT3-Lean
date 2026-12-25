import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthOneAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (9,1,J=12)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthOne
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 1 6 0 0 8=6843868450531860715463/81429584862485938176:=by
  exact MellinOddKKTwentyThreeCharge9DepthOneAnalyticPart0.strip_0_0

private theorem trace_1:strip next9 9 1 6 1 0 6=867694561425909226129/12602197657289490432:=by
  exact MellinOddKKTwentyThreeCharge9DepthOneAnalyticPart0.strip_1_0

private def totals : ℕ→ℚ
  | 0=>6843868450531860715463/81429584862485938176
  | _=>0

theorem original : trial next9 9 1 6=row9 1:=by
  have ancestry:∀i,i<1→strip next9 9 1 6 i 0 (6+(1-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
  rw [assemble _ _ _ _ totals _ ancestry trace_1]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthOne
