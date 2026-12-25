import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=23, (7,8,J=0)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEight
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 8 0 0 0 9=85367886038198822721684519890605/727081543024115938569487504499539968:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next7 7 8 0 1 0 8=6103512274887260846683475985161/13982337365848383434028605855760384:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next7 7 8 0 2 0 7=51813329623371827337435471981425/68163894658510869240889453546831872:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip next7 7 8 0 3 0 6=63537384228629851351267617779/79445098669593087693344351453184:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip next7 7 8 0 4 0 5=2988032843893087039660275004345/5422127984199728235070751986679808:=by
  rw [show 5=3+2 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2.strip_4_0]
  rw [MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3.strip_4_3]
  norm_num

private theorem trace_5:strip next7 7 8 0 5 0 4=22620602862632183682762725/89440534758065924477848387584:=by
  exact MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3.strip_5_0

private theorem trace_6:strip next7 7 8 0 6 0 3=972229001322207287789815/12947031432291870533251760128:=by
  exact MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3.strip_6_0

private theorem trace_7:strip next7 7 8 0 7 0 2=67988624608108576625/5177431924403573926920192:=by
  exact MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3.strip_7_0

private theorem trace_8:strip next7 7 8 0 8 0 0=0:=by
  rfl

private def totals : ℕ→ℚ
  | 0=>85367886038198822721684519890605/727081543024115938569487504499539968
  | 1=>6103512274887260846683475985161/13982337365848383434028605855760384
  | 2=>51813329623371827337435471981425/68163894658510869240889453546831872
  | 3=>63537384228629851351267617779/79445098669593087693344351453184
  | 4=>2988032843893087039660275004345/5422127984199728235070751986679808
  | 5=>22620602862632183682762725/89440534758065924477848387584
  | 6=>972229001322207287789815/12947031432291870533251760128
  | 7=>67988624608108576625/5177431924403573926920192
  | _=>0

theorem original : trial next7 7 8 0=row7 8:=by
  have ancestry:∀i,i<8→strip next7 7 8 0 i 0 (0+(8-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
    · exact trace_4
    · exact trace_5
    · exact trace_6
    · exact trace_7
  rw [assemble _ _ _ _ totals _ ancestry trace_8]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEight
