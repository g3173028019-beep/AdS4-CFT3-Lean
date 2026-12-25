import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 5, radial 8, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2
open MellinOddKKTwentyOneSourceGrid (grid5)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_2_6 : strip grid5 5 8 0 2 6 1=36091356455/10156096546790178816:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip grid5 5 8 0 3 0 3=704234638310771407121869/3121625380781069357285376000:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip grid5 5 8 0 3 3 3=-168575121012770829497/66851655847357397021491200:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip grid5 5 8 0 4 0 3=10300223960645468873075124877/73021060907230774405619515392000:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthEightAnalyticPart2
