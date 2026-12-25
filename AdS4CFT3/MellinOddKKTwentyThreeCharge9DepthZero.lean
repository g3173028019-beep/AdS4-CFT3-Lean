import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthZeroAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (9,0,J=14)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthZero
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 0 7 0 0 7=4434104978583163065/72057594037927936:=by
  exact MellinOddKKTwentyThreeCharge9DepthZeroAnalyticPart0.strip_0_0

private def totals : ℕ→ℚ
  | _=>0

theorem original : trial next9 9 0 7=row9 0:=by
  have ancestry:∀i,i<0→strip next9 9 0 7 i 0 (7+(0-i)+1)=totals i:=by
    intro i hi
    interval_cases i
  rw [assemble _ _ _ _ totals _ ancestry trace_0]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthZero
