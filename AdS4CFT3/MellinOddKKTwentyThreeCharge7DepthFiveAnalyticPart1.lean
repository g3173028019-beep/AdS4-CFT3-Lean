import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 7, radial 5, spin 6: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1
open MellinOddKKTwentyThreeSourceGrid (next7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_1_6 : strip next7 7 5 3 1 6 2=50409256149231485/1316775969849467731968:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip next7 7 5 3 2 0 7=289507970371346415503786662319663/74885834365768131109616395223040:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip next7 7 5 3 3 0 6=66482189311289504354967158683/27561955968262101991025541120:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip next7 7 5 3 4 0 5=813515932235944236858799183/1041585545312230598498058240:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_5_0 : strip next7 7 5 3 5 0 3=2175706909423048416399/20842812446347613962240:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthFiveAnalyticPart1
