import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart2
/-!
# Restore exactly the full original Ward equation at τ=23, (7,6,J=4)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSix
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 6 2 0 0 9=14931009571158276239293226901145/93638757593498301757234618564608:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next7 7 6 2 1 0 8=3889054814626525462695060076259/7722115144578169029182896472064:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip next7 7 6 2 2 0 7=469102957800984634066205978963/666129373124479788923417001984:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1.strip_2_6]
  norm_num

private theorem trace_3:strip next7 7 6 2 3 0 6=70695805130899267792472803597/128163095252418774258268766208:=by
  exact MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart1.strip_3_0

private theorem trace_4:strip next7 7 6 2 4 0 5=222608490125233174243095997947/879341236870762145605344034816:=by
  exact MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart2.strip_4_0

private theorem trace_5:strip next7 7 6 2 5 0 4=115257656065125962481694479/1796931443028852727846273024:=by
  exact MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart2.strip_5_0

private theorem trace_6:strip next7 7 6 2 6 0 2=257989311459733699575/36985600681867674124288:=by
  exact MellinOddKKTwentyThreeCharge7DepthSixAnalyticPart2.strip_6_0

private def totals : ℕ→ℚ
  | 0=>14931009571158276239293226901145/93638757593498301757234618564608
  | 1=>3889054814626525462695060076259/7722115144578169029182896472064
  | 2=>469102957800984634066205978963/666129373124479788923417001984
  | 3=>70695805130899267792472803597/128163095252418774258268766208
  | 4=>222608490125233174243095997947/879341236870762145605344034816
  | 5=>115257656065125962481694479/1796931443028852727846273024
  | _=>0

theorem original : trial next7 7 6 2=row7 6:=by
  have ancestry:∀i,i<6→strip next7 7 6 2 i 0 (2+(6-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSix
