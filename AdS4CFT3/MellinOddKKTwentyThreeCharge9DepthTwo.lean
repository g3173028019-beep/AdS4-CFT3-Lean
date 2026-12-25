import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (9,2,J=10)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwo
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 2 5 0 0 8=25249945906812174852413156471/428771313069706982845317120:=by
  exact MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0.strip_0_0

private theorem trace_1:strip next9 9 2 5 1 0 7=9094552928054625914885/101999037288686813184:=by
  exact MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0.strip_1_0

private theorem trace_2:strip next9 9 2 5 2 0 5=107555420269580994944915/3102991120782363459584:=by
  exact MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0.strip_2_0

private def totals : ℕ→ℚ
  | 0=>25249945906812174852413156471/428771313069706982845317120
  | 1=>9094552928054625914885/101999037288686813184
  | _=>0

theorem original : trial next9 9 2 5=row9 2:=by
  have ancestry:∀i,i<2→strip next9 9 2 5 i 0 (5+(2-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
  rw [assemble _ _ _ _ totals _ ancestry trace_2]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwo
