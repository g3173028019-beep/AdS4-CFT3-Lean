import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart3
/-!
# Restore exactly the full original Ward equation at τ=21, (7,7,J=0)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSeven
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid7 7 7 0 0 0 8=51598113110634098574452203/114189313352871169852409118720:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart0.strip_0_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid7 7 7 0 1 0 7=24358770035446842654342953/15602790792143327864448614400:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart0.strip_1_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid7 7 7 0 2 0 6=240105693334824049440464275/97361414542974365874159353856:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1.strip_2_0]
  rw [MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1.strip_2_3]
  norm_num

private theorem trace_3:strip grid7 7 7 0 3 0 5=90602467442933900347896227/39716194743637561836778291200:=by
  rw [show 5=3+2 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2.strip_3_0]
  rw [MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2.strip_3_3]
  norm_num

private theorem trace_4:strip grid7 7 7 0 4 0 4=400243425629580747371681/302525702148801740553584640:=by
  exact MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2.strip_4_0

private theorem trace_5:strip grid7 7 7 0 5 0 3=45486540983405688599/95181837599836943155200:=by
  exact MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2.strip_5_0

private theorem trace_6:strip grid7 7 7 0 6 0 2=65414259796333845/660457155033351323648:=by
  exact MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart3.strip_6_0

private theorem trace_7:strip grid7 7 7 0 7 0 0=0:=by
  rfl

private def totals : ℕ→ℚ
  | 0=>51598113110634098574452203/114189313352871169852409118720
  | 1=>24358770035446842654342953/15602790792143327864448614400
  | 2=>240105693334824049440464275/97361414542974365874159353856
  | 3=>90602467442933900347896227/39716194743637561836778291200
  | 4=>400243425629580747371681/302525702148801740553584640
  | 5=>45486540983405688599/95181837599836943155200
  | 6=>65414259796333845/660457155033351323648
  | _=>0

theorem original : trial grid7 7 7 0=row7 7:=by
  have ancestry:∀i,i<7→strip grid7 7 7 0 i 0 (0+(7-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSeven
