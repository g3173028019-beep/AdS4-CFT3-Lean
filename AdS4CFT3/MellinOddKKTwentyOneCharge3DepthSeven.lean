import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart3
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart4
/-!
# Restore exactly the full original Ward equation at τ=21, (3,7,J=4)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSeven
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 7 2 0 0 10=1196039790944156407681905204909/229325848126825818877377558609920:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 7 2 1 0 9=2125627785954247703337327238202689/173696225283850018919175812945018880:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1.strip_1_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid3 3 7 2 2 0 8=295397819426281469711418367694395/20626426752457189746652127787220992:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1.strip_2_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2.strip_2_3]
  rw [MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip grid3 3 7 2 3 0 7=807079055030652793593938747105/77542957716004472731774916493312:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2.strip_3_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2.strip_3_3]
  rw [MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart3.strip_3_6]
  norm_num

private theorem trace_4:strip grid3 3 7 2 4 0 6=142045634604609049928915546137/28719613968890545456212932034560:=by
  exact MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart3.strip_4_0

private theorem trace_5:strip grid3 3 7 2 5 0 5=6197257641643006485893414621/4102801995555792208030418862080:=by
  exact MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart3.strip_5_0

private theorem trace_6:strip grid3 3 7 2 6 0 4=1086393644996737461687527/4006642573784953328154705920:=by
  exact MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart3.strip_6_0

private theorem trace_7:strip grid3 3 7 2 7 0 2=5631190100571143418345/257509374721062539483938816:=by
  exact MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart4.strip_7_0

private def totals : ℕ→ℚ
  | 0=>1196039790944156407681905204909/229325848126825818877377558609920
  | 1=>2125627785954247703337327238202689/173696225283850018919175812945018880
  | 2=>295397819426281469711418367694395/20626426752457189746652127787220992
  | 3=>807079055030652793593938747105/77542957716004472731774916493312
  | 4=>142045634604609049928915546137/28719613968890545456212932034560
  | 5=>6197257641643006485893414621/4102801995555792208030418862080
  | 6=>1086393644996737461687527/4006642573784953328154705920
  | _=>0

theorem original : trial grid3 3 7 2=row3 7:=by
  have ancestry:∀i,i<7→strip grid3 3 7 2 i 0 (2+(7-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSeven
