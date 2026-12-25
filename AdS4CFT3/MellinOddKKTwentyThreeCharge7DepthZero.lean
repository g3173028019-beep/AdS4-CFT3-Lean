import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthZeroAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (7,0,J=16)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthZero
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 0 8 0 0 8=1734557675018270184225/64563604257983430656:=by
  exact MellinOddKKTwentyThreeCharge7DepthZeroAnalyticPart0.strip_0_0

private def totals : ℕ→ℚ
  | _=>0

theorem original : trial next7 7 0 8=row7 0:=by
  have ancestry:∀i,i<0→strip next7 7 0 8 i 0 (8+(0-i)+1)=totals i:=by
    intro i hi
    interval_cases i
  rw [assemble _ _ _ _ totals _ ancestry trace_0]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthZero
