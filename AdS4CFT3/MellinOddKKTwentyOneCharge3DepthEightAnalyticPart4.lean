import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 3, radial 8, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4
open MellinOddKKTwentyOneSourceGrid (grid3)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_6_0 : strip grid3 3 8 1 6 0 4=71802395331566821154282399/1541555730263760793007523102720:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_7_0 : strip grid3 3 8 1 7 0 3=7070837718763597505/992907381008401111711744:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_8_0 : strip grid3 3 8 1 8 0 1=129175439645765625/260637018948443865874432:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthEightAnalyticPart4
