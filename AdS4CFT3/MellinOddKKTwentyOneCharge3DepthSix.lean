import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSixAnalyticPart2
/-!
# Restore exactly the full original Ward equation at τ=21, (3,6,J=6)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSix
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 6 3 0 0 10=12829052477742103414503402812807/341283476341192688710434842214400:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 6 3 1 0 9=67128114350052630723004468910177/813057693636370817221918300569600:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0.strip_1_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid3 3 6 3 2 0 8=9801195380004717170367012376477/112303593933523719128777465266176:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1.strip_2_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyOneCharge3DepthSixAnalyticPart1.strip_2_6]
  norm_num

private theorem trace_3:strip grid3 3 6 3 3 0 7=7935072993619238183674628581/145188873863637645932485410816:=by
  exact MellinOddKKTwentyOneCharge3DepthSixAnalyticPart2.strip_3_0

private theorem trace_4:strip grid3 3 6 3 4 0 6=1239925663899304891160471473207/59419890970118369909406066278400:=by
  exact MellinOddKKTwentyOneCharge3DepthSixAnalyticPart2.strip_4_0

private theorem trace_5:strip grid3 3 6 3 5 0 5=87004947510983701389606703/19204877495190164805884313600:=by
  exact MellinOddKKTwentyOneCharge3DepthSixAnalyticPart2.strip_5_0

private theorem trace_6:strip grid3 3 6 3 6 0 3=53280361603815002823775/123380172280146116921524224:=by
  exact MellinOddKKTwentyOneCharge3DepthSixAnalyticPart2.strip_6_0

private def totals : ℕ→ℚ
  | 0=>12829052477742103414503402812807/341283476341192688710434842214400
  | 1=>67128114350052630723004468910177/813057693636370817221918300569600
  | 2=>9801195380004717170367012376477/112303593933523719128777465266176
  | 3=>7935072993619238183674628581/145188873863637645932485410816
  | 4=>1239925663899304891160471473207/59419890970118369909406066278400
  | 5=>87004947510983701389606703/19204877495190164805884313600
  | _=>0

theorem original : trial grid3 3 6 3=row3 6:=by
  have ancestry:∀i,i<6→strip grid3 3 6 3 i 0 (3+(6-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSix
