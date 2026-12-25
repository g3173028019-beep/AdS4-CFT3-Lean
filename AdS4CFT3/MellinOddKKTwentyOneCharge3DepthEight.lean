import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart1
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart3
import AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4
/-!
# Restore exactly the full original Ward equation at τ=21, (3,8,J=2)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEight
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid3 3 8 1 0 0 10=52807308450973891684195754763263/157153727637769064736397164093112320:=by
  rw [show 10=3+7 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart0.strip_0_0]
  rw [show 7=3+4 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart0.strip_0_3]
  rw [show 4=3+1 by decide,partition_strip,show 6+3=9 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart0.strip_0_6]
  rw [MellinOddKKTwentyOneCharge3DepthEightAnalyticPart0.strip_0_9]
  norm_num

private theorem trace_1:strip grid3 3 8 1 1 0 9=20994596237372470322835674159593/25256849084641456832635258514964480:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart1.strip_1_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart1.strip_1_3]
  rw [MellinOddKKTwentyOneCharge3DepthEightAnalyticPart1.strip_1_6]
  norm_num

private theorem trace_2:strip grid3 3 8 1 2 0 8=8559602820617980405288857025/8124905495978409826674945294336:=by
  rw [show 8=3+5 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart1.strip_2_0]
  rw [show 5=3+2 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2.strip_2_3]
  rw [MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2.strip_2_6]
  norm_num

private theorem trace_3:strip grid3 3 8 1 3 0 7=14247973455585539619744882125/16616348082000958442523196391424:=by
  rw [show 7=3+4 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2.strip_3_0]
  rw [show 4=3+1 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart2.strip_3_3]
  rw [MellinOddKKTwentyOneCharge3DepthEightAnalyticPart3.strip_3_6]
  norm_num

private theorem trace_4:strip grid3 3 8 1 4 0 6=8817206389257373656552930119/18462608980001064936136884879360:=by
  rw [show 6=3+3 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge3DepthEightAnalyticPart3.strip_4_0]
  rw [MellinOddKKTwentyOneCharge3DepthEightAnalyticPart3.strip_4_3]
  norm_num

private theorem trace_5:strip grid3 3 8 1 5 0 5=447377316439864652802006697/2443580600294258594488705351680:=by
  exact MellinOddKKTwentyOneCharge3DepthEightAnalyticPart3.strip_5_0

private theorem trace_6:strip grid3 3 8 1 6 0 4=71802395331566821154282399/1541555730263760793007523102720:=by
  exact MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4.strip_6_0

private theorem trace_7:strip grid3 3 8 1 7 0 3=7070837718763597505/992907381008401111711744:=by
  exact MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4.strip_7_0

private theorem trace_8:strip grid3 3 8 1 8 0 1=129175439645765625/260637018948443865874432:=by
  exact MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4.strip_8_0

private def totals : ℕ→ℚ
  | 0=>52807308450973891684195754763263/157153727637769064736397164093112320
  | 1=>20994596237372470322835674159593/25256849084641456832635258514964480
  | 2=>8559602820617980405288857025/8124905495978409826674945294336
  | 3=>14247973455585539619744882125/16616348082000958442523196391424
  | 4=>8817206389257373656552930119/18462608980001064936136884879360
  | 5=>447377316439864652802006697/2443580600294258594488705351680
  | 6=>71802395331566821154282399/1541555730263760793007523102720
  | 7=>7070837718763597505/992907381008401111711744
  | _=>0

theorem original : trial grid3 3 8 1=row3 8:=by
  have ancestry:∀i,i<8→strip grid3 3 8 1 i 0 (1+(8-i)+1)=totals i:=by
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
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEight
