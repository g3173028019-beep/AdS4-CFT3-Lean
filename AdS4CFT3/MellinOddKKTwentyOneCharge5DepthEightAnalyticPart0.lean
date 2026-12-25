import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 5, radial 8, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0
open MellinOddKKTwentyOneSourceGrid (grid5)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip grid5 5 8 0 0 0 3=37233009624572345597/697529217886954979328000:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_3 : strip grid5 5 8 0 0 3 3=-281743288198924655165872747/57964004937212645729732080435200:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_6 : strip grid5 5 8 0 0 6 3=234552702296057363/6329279367959639438131200:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip grid5 5 8 0 1 0 3=9351079939213243534207/57666048309998106181632000:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart0
