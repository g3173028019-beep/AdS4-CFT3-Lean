import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 3, radial 6, spin 6: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0
open MellinOddKKTwentyOneSourceGrid (grid3)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip grid3 3 6 3 0 0 3=10165742717709925203/273638713359031336960:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_3 : strip grid3 3 6 3 0 3 3=307463086332773865370673/650692767467967013275566080:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_6 : strip grid3 3 6 3 0 6 3=-11690159765066503289943/363575082705822770895257600:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_9 : strip grid3 3 6 3 0 9 1=23155865733/3602879701896396800:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip grid3 3 6 3 1 0 3=8885426765948287052875/109263938244261212848128:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSixAnalyticPart0
