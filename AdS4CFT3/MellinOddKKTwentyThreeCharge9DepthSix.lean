import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart2
/-!
# Restore exactly the full original Ward equation at τ=23, (9,6,J=2)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSix
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 6 1 0 0 8=1464491551601791327054748261047/19616073745578540171196136161280:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0.strip_0_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next9 9 6 1 1 0 7=31857221199696208200178800215/122600460909865876069975851008:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0.strip_1_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next9 9 6 1 2 0 6=177684529579757060933876613/451234673941353978910474240:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1.strip_2_0]
  rw [MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1.strip_2_3]
  norm_num

private theorem trace_3:strip next9 9 6 1 3 0 5=1264903593454298070592530831/3831264403433308627186745344:=by
  exact MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1.strip_3_0

private theorem trace_4:strip next9 9 6 1 4 0 4=7563205407300887210998728783/47080114299243165575460945920:=by
  exact MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart1.strip_4_0

private theorem trace_5:strip next9 9 6 1 5 0 3=1117962564755793466291965/26102885952201351881555968:=by
  exact MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart2.strip_5_0

private theorem trace_6:strip next9 9 6 1 6 0 1=5439477711195/1119713543323648:=by
  exact MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart2.strip_6_0

private def totals : ℕ→ℚ
  | 0=>1464491551601791327054748261047/19616073745578540171196136161280
  | 1=>31857221199696208200178800215/122600460909865876069975851008
  | 2=>177684529579757060933876613/451234673941353978910474240
  | 3=>1264903593454298070592530831/3831264403433308627186745344
  | 4=>7563205407300887210998728783/47080114299243165575460945920
  | 5=>1117962564755793466291965/26102885952201351881555968
  | _=>0

theorem original : trial next9 9 6 1=row9 6:=by
  have ancestry:∀i,i<6→strip next9 9 6 1 i 0 (1+(6-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
    · exact trace_5
  rw [assemble _ _ _ _ totals _ ancestry trace_6]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSix
