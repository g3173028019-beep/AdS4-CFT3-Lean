import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 9, radial 6, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart2
open MellinOddKKTwentyThreeSourceGrid (next9)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_5_0 : strip next9 9 6 1 5 0 3=1117962564755793466291965/26102885952201351881555968:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_6_0 : strip next9 9 6 1 6 0 1=5439477711195/1119713543323648:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthSixAnalyticPart2
