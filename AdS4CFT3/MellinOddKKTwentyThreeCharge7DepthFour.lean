import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=23, (7,4,J=8)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFour
open MellinOddKKTwentyThreeSourceGrid (next7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip next7 7 4 4 0 0 9=165987192823479562641159773765/34035691822774128172962152448:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip next7 7 4 4 1 0 8=24066204226759377535142495963/2031716375776457703328579584:=by
  exact MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0.strip_1_0

private theorem trace_2:strip next7 7 4 4 2 0 7=13802575674182259893498701076943/1216066905751200621179793571840:=by
  exact MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart0.strip_2_0

private theorem trace_3:strip next7 7 4 4 3 0 6=290520760525758630582223547/57719215220922093844561920:=by
  exact MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart1.strip_3_0

private theorem trace_4:strip next7 7 4 4 4 0 4=72691793743757349027986733/84005727117380534759587840:=by
  exact MellinOddKKTwentyThreeCharge7DepthFourAnalyticPart1.strip_4_0

private def totals : ℕ→ℚ
  | 0=>165987192823479562641159773765/34035691822774128172962152448
  | 1=>24066204226759377535142495963/2031716375776457703328579584
  | 2=>13802575674182259893498701076943/1216066905751200621179793571840
  | 3=>290520760525758630582223547/57719215220922093844561920
  | _=>0

theorem original : trial next7 7 4 4=row7 4:=by
  have ancestry:∀i,i<4→strip next7 7 4 4 i 0 (4+(4-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
  rw [assemble _ _ _ _ totals _ ancestry trace_4]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFour
