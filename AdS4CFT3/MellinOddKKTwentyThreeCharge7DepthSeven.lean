import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=23, (7,7,J=2)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSeven
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 7 1 0 0 9=19085815534829274693363161111855/1923496145566444281929861123014656:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next7 7 7 1 1 0 8=23672963470132656638433841058591/690485795844364614026103992877056:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next7 7 7 1 2 0 7=30385475071622351273488280335725/561019709123546248896209494212608:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip next7 7 7 1 3 0 6=589699911366000658709142424819/11769644247347124102717681696768:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip next7 7 7 1 4 0 5=1970808464837549254790321565/67821531567159846336582385664:=by
  exact MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart2.strip_4_0

private theorem trace_5:strip next7 7 7 1 5 0 4=439820358532091624427874533/41900070337111964620253298688:=by
  exact MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3.strip_5_0

private theorem trace_6:strip next7 7 7 1 6 0 3=56334493326257824610117925/25894062864583741066503520256:=by
  exact MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3.strip_6_0

private theorem trace_7:strip next7 7 7 1 7 0 1=131388263703675/662870417647599616:=by
  exact MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3.strip_7_0

private def totals : ℕ→ℚ
  | 0=>19085815534829274693363161111855/1923496145566444281929861123014656
  | 1=>23672963470132656638433841058591/690485795844364614026103992877056
  | 2=>30385475071622351273488280335725/561019709123546248896209494212608
  | 3=>589699911366000658709142424819/11769644247347124102717681696768
  | 4=>1970808464837549254790321565/67821531567159846336582385664
  | 5=>439820358532091624427874533/41900070337111964620253298688
  | 6=>56334493326257824610117925/25894062864583741066503520256
  | _=>0

theorem original : trial next7 7 7 1=row7 7:=by
  have ancestry:∀i,i<7→strip next7 7 7 1 i 0 (1+(7-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSeven
