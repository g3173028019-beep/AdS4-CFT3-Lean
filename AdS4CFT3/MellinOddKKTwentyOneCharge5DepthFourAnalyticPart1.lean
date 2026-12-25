import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 5, radial 4, spin 8: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFourAnalyticPart1
open MellinOddKKTwentyOneSourceGrid (grid5)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_3_0 : strip grid5 5 4 4 3 0 6=873800135018666553686968123/758902417148643609264783360:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip grid5 5 4 4 4 0 4=67030524456081912862871/360181498409417944596480:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthFourAnalyticPart1
