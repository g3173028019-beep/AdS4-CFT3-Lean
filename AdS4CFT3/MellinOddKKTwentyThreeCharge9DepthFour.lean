import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=23, (9,4,J=6)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFour
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 4 3 0 0 8=1942162127778447480337727711873/275619559682621019910255411200:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0.strip_0_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next9 9 4 3 1 0 7=4544997838389289046049792053971/245473670342334345857571225600:=by
  exact MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0.strip_1_0

private theorem trace_2:strip next9 9 4 3 2 0 6=8889130281118457640944871479/469806067640831283937935360:=by
  exact MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0.strip_2_0

private theorem trace_3:strip next9 9 4 3 3 0 5=7150666982929937064641939239/807479178757678769268326400:=by
  exact MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart1.strip_3_0

private theorem trace_4:strip next9 9 4 3 4 0 3=79038500757722375168127/49582707240040451276800:=by
  exact MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart1.strip_4_0

private def totals : ℕ→ℚ
  | 0=>1942162127778447480337727711873/275619559682621019910255411200
  | 1=>4544997838389289046049792053971/245473670342334345857571225600
  | 2=>8889130281118457640944871479/469806067640831283937935360
  | 3=>7150666982929937064641939239/807479178757678769268326400
  | _=>0

theorem original : trial next9 9 4 3=row9 4:=by
  have ancestry:∀i,i<4→strip next9 9 4 3 i 0 (3+(4-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
  rw [assemble _ _ _ _ totals _ ancestry trace_4]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFour
