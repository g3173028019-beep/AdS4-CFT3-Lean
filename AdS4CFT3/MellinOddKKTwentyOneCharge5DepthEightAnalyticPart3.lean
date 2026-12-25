import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 5, radial 8, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3
open MellinOddKKTwentyOneSourceGrid (grid5)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_4_3 : strip grid5 5 8 0 4 3 2=-2675344284887720033/4861938607080537965199360:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_5_0 : strip grid5 5 8 0 5 0 4=47439784786920984630949/794652766012981530486374400:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_6_0 : strip grid5 5 8 0 6 0 3=201644246314953418794377/12165054689581445651890176000:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_7_0 : strip grid5 5 8 0 7 0 2=3760658566744684927/1376137408323692947046400:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart3
