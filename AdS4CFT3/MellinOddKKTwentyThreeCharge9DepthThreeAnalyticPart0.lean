import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 9, radial 3, spin 8: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0
open MellinOddKKTwentyThreeSourceGrid (next9)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip next9 9 3 4 0 0 8=6434914684916991093491743741/250116599290662406659768320:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip next9 9 3 4 1 0 7=72144959647543473797114858337/1328744433731644035380019200:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip next9 9 3 4 2 0 6=75172926020319141720717253/1906376518983707367833600:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip next9 9 3 4 3 0 4=4946434223203935868959541/504842110080411867545600:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthThreeAnalyticPart0
