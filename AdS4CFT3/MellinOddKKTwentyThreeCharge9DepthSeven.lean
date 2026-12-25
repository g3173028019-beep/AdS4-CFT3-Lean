import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=23, (9,7,J=0)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSeven
open MellinOddKKTwentyThreeSourceGrid (next9 row9)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next9 9 7 0 0 0 8=2928516277551940017929962993/3079267390294305724548230676480:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart0.strip_0_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next9 9 7 0 1 0 7=671053193239980749157326755/183900691364798814104963776512:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart0.strip_1_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next9 9 7 0 2 0 6=249045898985756108301246169/39595842638353811649394114560:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart1.strip_2_0]
  rw [MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart1.strip_2_3]
  norm_num

private theorem trace_3:strip next9 9 7 0 3 0 5=1512340015011476008715925655/241369657416298443512764956672:=by
  rw [show 5=3+2 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip next9 9 7 0 4 0 4=56814574276062668454892925/14667266377841140044662833152:=by
  exact MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart2.strip_4_0

private theorem trace_5:strip next9 9 7 0 5 0 3=1564069989518878450955503/1057166881064154751203016704:=by
  exact MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart2.strip_5_0

private theorem trace_6:strip next9 9 7 0 6 0 2=4003072106307281425/12428046048977284497408:=by
  exact MellinOddKKTwentyThreeCharge9DepthSevenAnalyticPart3.strip_6_0

private theorem trace_7:strip next9 9 7 0 7 0 0=0:=by
  rfl

private def totals : ℕ→ℚ
  | 0=>2928516277551940017929962993/3079267390294305724548230676480
  | 1=>671053193239980749157326755/183900691364798814104963776512
  | 2=>249045898985756108301246169/39595842638353811649394114560
  | 3=>1512340015011476008715925655/241369657416298443512764956672
  | 4=>56814574276062668454892925/14667266377841140044662833152
  | 5=>1564069989518878450955503/1057166881064154751203016704
  | 6=>4003072106307281425/12428046048977284497408
  | _=>0

theorem original : trial next9 9 7 0=row9 7:=by
  have ancestry:∀i,i<7→strip next9 9 7 0 i 0 (0+(7-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
    · exact trace_5
    · exact trace_6
  rw [assemble _ _ _ _ totals _ ancestry trace_7]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSeven
