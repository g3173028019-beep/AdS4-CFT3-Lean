import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=23, (9,5,J=4)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFive
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 5 2 0 0 8=2965255352159028668401811521037/2705665344217729678785673953280:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0.strip_0_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next9 9 5 2 1 0 7=570890389234261299547050358823/169104084013608104924104622080:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0.strip_1_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next9 9 5 2 2 0 6=350464747555714298444478059/80911044982587610011533312:=by
  exact MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1.strip_2_0

private theorem trace_3:strip next9 9 5 2 3 0 5=893255992069520439128533507/310853095613250192875192320:=by
  exact MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1.strip_3_0

private theorem trace_4:strip next9 9 5 2 4 0 4=26382760889142527358929551381/26902922456710380328834826240:=by
  exact MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1.strip_4_0

private theorem trace_5:strip next9 9 5 2 5 0 2=1203432110673679675/8772675683554951168:=by
  exact MellinOddKKTwentyThreeCharge9DepthFiveAnalyticPart1.strip_5_0

private def totals : ℕ→ℚ
  | 0=>2965255352159028668401811521037/2705665344217729678785673953280
  | 1=>570890389234261299547050358823/169104084013608104924104622080
  | 2=>350464747555714298444478059/80911044982587610011533312
  | 3=>893255992069520439128533507/310853095613250192875192320
  | 4=>26382760889142527358929551381/26902922456710380328834826240
  | _=>0

theorem original : trial next9 9 5 2=row9 5:=by
  have ancestry:∀i,i<5→strip next9 9 5 2 i 0 (2+(5-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
  rw [assemble _ _ _ _ totals _ ancestry trace_5]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFive
