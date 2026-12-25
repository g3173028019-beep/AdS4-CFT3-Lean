import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=21, (5,7,J=2)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSeven
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid5 5 7 1 0 0 9=8712916795685789080792008634289/2367829601685136578059555485777920:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid5 5 7 1 1 0 8=404568434363904903356279976629/36997337526330259032180554465280:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid5 5 7 1 2 0 7=119229768133924976072609563139/7788913163437949269932748308480:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip grid5 5 7 1 3 0 6=5546135551938481098713106721/432717397968774959440708239360:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip grid5 5 7 1 4 0 5=26618048030288941873084615933/3894456581718974634966374154240:=by
  exact MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2.strip_4_0

private theorem trace_5:strip grid5 5 7 1 5 0 4=15094093407508209912150361/6569129532373980652020695040:=by
  exact MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart3.strip_5_0

private theorem trace_6:strip grid5 5 7 1 6 0 3=29030440840140895081507/64880291677767710143414272:=by
  exact MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart3.strip_6_0

private theorem trace_7:strip grid5 5 7 1 7 0 1=4803355164125/124509398956507136:=by
  exact MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart3.strip_7_0

private def totals : ℕ→ℚ
  | 0=>8712916795685789080792008634289/2367829601685136578059555485777920
  | 1=>404568434363904903356279976629/36997337526330259032180554465280
  | 2=>119229768133924976072609563139/7788913163437949269932748308480
  | 3=>5546135551938481098713106721/432717397968774959440708239360
  | 4=>26618048030288941873084615933/3894456581718974634966374154240
  | 5=>15094093407508209912150361/6569129532373980652020695040
  | 6=>29030440840140895081507/64880291677767710143414272
  | _=>0

theorem original : trial grid5 5 7 1=row5 7:=by
  have ancestry:∀i,i<7→strip grid5 5 7 1 i 0 (1+(7-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSeven
