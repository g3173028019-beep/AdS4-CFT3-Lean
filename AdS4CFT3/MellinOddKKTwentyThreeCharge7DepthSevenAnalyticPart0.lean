import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 7, radial 7, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0
open MellinOddKKTwentyThreeSourceGrid (next7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip next7 7 7 1 0 0 3=1742219697548872405485/167525659238024177778688:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_3 : strip next7 7 7 1 0 3 3=-13625968240663953208225/28523373161539156062502912:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_6 : strip next7 7 7 1 0 6 3=30797152427635/67701478502260801536:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip next7 7 7 1 1 0 3=2650354861406453273975733/75554072316348904178188288:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart0
