import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 3, radial 7, spin 4: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1
open MellinOddKKTwentyOneSourceGrid (grid3)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_1_0 : strip grid3 3 7 2 1 0 3=6622012777994519602775/528109034847262528765952:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_3 : strip grid3 3 7 2 1 3 3=-149613866830765651439456547/502887905337618306210021244928:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_6 : strip grid3 3 7 2 1 6 3=-139381971396149726563/35059025832347195764899840:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip grid3 3 7 2 2 0 3=41623097291472816260465/2886595974562878140186624:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart1
