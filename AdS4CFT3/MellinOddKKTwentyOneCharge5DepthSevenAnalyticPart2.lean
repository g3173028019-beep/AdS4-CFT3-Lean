import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 5, radial 7, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2
open MellinOddKKTwentyOneSourceGrid (grid5)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_2_6 : strip grid5 5 7 1 2 6 1=-36091356455/520825463937957888:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip grid5 5 7 1 3 0 3=11904980207241421897475/924926038749946476232704:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip grid5 5 7 1 3 3 3=-967757929277210143023/17827108225961972539064320:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip grid5 5 7 1 4 0 5=26618048030288941873084615933/3894456581718974634966374154240:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthSevenAnalyticPart2
