import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0
import AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFourAnalyticPart1
/-!
# Restore exactly the full original Ward equation at τ=21, (5,4,J=8)

Every newly contributing primary and descendant strip is independently
checked with the analytic marked spin-cap. The last angular strip
contains only lower spin and therefore never inserts the unknown
being solved. The data are not inferred by fitting a loop norm.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFour
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
open MellinOddKKIndividualTraceStrips (strip assemble partition_strip)
open MellinOddKKHigherRowCertificate (trial)
set_option maxRecDepth 40000

private theorem trace_0:strip grid5 5 4 4 0 0 9=3879640635124823183283315979099/2622766753665712313619091292160:=by
  rw [show 9=3+6 by decide,partition_strip,show 0+3=3 by decide,MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0.strip_0_0]
  rw [show 6=3+3 by decide,partition_strip,show 3+3=6 by decide,MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0.strip_0_3]
  rw [MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0.strip_0_6]
  norm_num

private theorem trace_1:strip grid5 5 4 4 1 0 8=65528985819488198863804407497/20490365263013377450149150720:=by
  exact MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0.strip_1_0

private theorem trace_2:strip grid5 5 4 4 2 0 7=5209188228910544388197134633/1862760478455761586377195520:=by
  exact MellinOddKKTwentyOneCharge5DepthFourAnalyticPart0.strip_2_0

private theorem trace_3:strip grid5 5 4 4 3 0 6=873800135018666553686968123/758902417148643609264783360:=by
  exact MellinOddKKTwentyOneCharge5DepthFourAnalyticPart1.strip_3_0

private theorem trace_4:strip grid5 5 4 4 4 0 4=67030524456081912862871/360181498409417944596480:=by
  exact MellinOddKKTwentyOneCharge5DepthFourAnalyticPart1.strip_4_0

private def totals : ℕ→ℚ
  | 0=>3879640635124823183283315979099/2622766753665712313619091292160
  | 1=>65528985819488198863804407497/20490365263013377450149150720
  | 2=>5209188228910544388197134633/1862760478455761586377195520
  | 3=>873800135018666553686968123/758902417148643609264783360
  | _=>0

theorem original : trial grid5 5 4 4=row5 4:=by
  have ancestry:∀i,i<4→strip grid5 5 4 4 i 0 (4+(4-i)+1)=totals i:=by
    intro i hi
    interval_cases i
    · exact trace_0
    · exact trace_1
    · exact trace_2
    · exact trace_3
  rw [assemble _ _ _ _ totals _ ancestry trace_4]
  decide +kernel

#print axioms original
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFour
