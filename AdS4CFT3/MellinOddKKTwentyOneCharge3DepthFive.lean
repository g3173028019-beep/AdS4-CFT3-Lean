import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart2
/-!
# Restore exactly the full original Ward equation at τ=21, (3,5,J=8)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFive
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 5 4 0 0 10=9982132947309505485843917721/59942837753404709545013411840:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 5 4 1 0 9=5976674410486943481843809595343/17803022812761198734868983316480:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart0.strip_1_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid3 3 5 4 2 0 8=17240335853083491715993960073/55634446289878746046465572864:=by
  exact MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1.strip_2_0

private theorem trace_3:strip grid3 3 5 4 3 0 7=910804544034590149117687/5776001483583756856983552:=by
  exact MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1.strip_3_0

private theorem trace_4:strip grid3 3 5 4 4 0 6=127208052084408079121728087/2943621496818981272299765760:=by
  exact MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart1.strip_4_0

private theorem trace_5:strip grid3 3 5 4 5 0 4=1754651788534122556673/349266907548526491729920:=by
  exact MellinOddKKTwentyOneCharge3DepthFiveAnalyticPart2.strip_5_0

private def totals : ℕ→ℚ
  | 0=>9982132947309505485843917721/59942837753404709545013411840
  | 1=>5976674410486943481843809595343/17803022812761198734868983316480
  | 2=>17240335853083491715993960073/55634446289878746046465572864
  | 3=>910804544034590149117687/5776001483583756856983552
  | 4=>127208052084408079121728087/2943621496818981272299765760
  | _=>0

theorem original : trial grid3 3 5 4=row3 5:=by
  have ancestry:∀i,i<5→strip grid3 3 5 4 i 0 (4+(5-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthFive
