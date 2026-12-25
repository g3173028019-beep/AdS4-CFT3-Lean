import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0
/-!
# Restore exactly the full original Ward equation at τ=23, (9,3,J=8)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThree
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 3 4 0 0 8=6434914684916991093491743741/250116599290662406659768320:=by
  exact MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0.strip_0_0

private theorem trace_1:strip next9 9 3 4 1 0 7=72144959647543473797114858337/1328744433731644035380019200:=by
  exact MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0.strip_1_0

private theorem trace_2:strip next9 9 3 4 2 0 6=75172926020319141720717253/1906376518983707367833600:=by
  exact MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0.strip_2_0

private theorem trace_3:strip next9 9 3 4 3 0 4=4946434223203935868959541/504842110080411867545600:=by
  exact MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0.strip_3_0

private def totals : ℕ→ℚ
  | 0=>6434914684916991093491743741/250116599290662406659768320
  | 1=>72144959647543473797114858337/1328744433731644035380019200
  | 2=>75172926020319141720717253/1906376518983707367833600
  | _=>0

theorem original : trial next9 9 3 4=row9 3:=by
  have ancestry:∀i,i<3→strip next9 9 3 4 i 0 (4+(3-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
  rw [assemble _ _ _ _ totals _ ancestry trace_3]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThree
