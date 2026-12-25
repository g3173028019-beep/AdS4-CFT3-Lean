import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthOneAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (7,1,J=14)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthOne
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 1 7 0 0 9=94167049790284756109045/2605746715599550021632:=by
  exact MellinOddKKTwentyThreeCharge7DepthOneAnalyticPart0.strip_0_0

private theorem trace_1:strip next7 7 1 7 1 0 7=84734688090904324079945/2977996246399485739008:=by
  exact MellinOddKKTwentyThreeCharge7DepthOneAnalyticPart0.strip_1_0

private def totals : ℕ→ℚ
  | 0=>94167049790284756109045/2605746715599550021632
  | _=>0

theorem original : trial next7 7 1 7=row7 1:=by
  have ancestry:∀i,i<1→strip next7 7 1 7 i 0 (7+(1-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
  rw [assemble _ _ _ _ totals _ ancestry trace_1]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthOne
