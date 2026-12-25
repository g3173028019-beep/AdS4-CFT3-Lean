import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 7, radial 7, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_3_0 : strip grid7 7 7 0 3 0 3=4443396009767356046539/1940404277097789810278400:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip grid7 7 7 0 3 3 2=-17226377480619729/1983308289601618051072:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip grid7 7 7 0 4 0 4=400243425629580747371681/302525702148801740553584640:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_5_0 : strip grid7 7 7 0 5 0 3=45486540983405688599/95181837599836943155200:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart2
