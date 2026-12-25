import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSixAnalyticPart2
/-!
# Restore exactly the full original Ward equation at τ=21, (5,6,J=4)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSix
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid5 5 6 2 0 0 9=125872623069613916153348341817279/2326288731480134181953247494799360:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid5 5 6 2 1 0 8=300608756879554840751497010941/2025269698411040572631584604160:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0.strip_1_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart0.strip_1_3]
  rw [MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid5 5 6 2 2 0 7=481572060598916317713009073561/2596304387812649756644249436160:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1.strip_2_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1.strip_2_3]
  rw [MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1.strip_2_6]
  norm_num

private theorem trace_3:strip grid5 5 6 2 3 0 6=8106869662361526858847192541/61192359308715650829999144960:=by
  exact MellinOddKKTwentyOneCharge5DepthSixAnalyticPart1.strip_3_0

private theorem trace_4:strip grid5 5 6 2 4 0 5=21644507127056847956145595057/384637687083355519502851768320:=by
  exact MellinOddKKTwentyOneCharge5DepthSixAnalyticPart2.strip_4_0

private theorem trace_5:strip grid5 5 6 2 5 0 4=227877552701541606231193/17073760967833607932477440:=by
  exact MellinOddKKTwentyOneCharge5DepthSixAnalyticPart2.strip_5_0

private theorem trace_6:strip grid5 5 6 2 6 0 2=580611116420745956595/423535155791221282045952:=by
  exact MellinOddKKTwentyOneCharge5DepthSixAnalyticPart2.strip_6_0

private def totals : ℕ→ℚ
  | 0=>125872623069613916153348341817279/2326288731480134181953247494799360
  | 1=>300608756879554840751497010941/2025269698411040572631584604160
  | 2=>481572060598916317713009073561/2596304387812649756644249436160
  | 3=>8106869662361526858847192541/61192359308715650829999144960
  | 4=>21644507127056847956145595057/384637687083355519502851768320
  | 5=>227877552701541606231193/17073760967833607932477440
  | _=>0

theorem original : trial grid5 5 6 2=row5 6:=by
  have ancestry:∀i,i<6→strip grid5 5 6 2 i 0 (2+(6-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSix
