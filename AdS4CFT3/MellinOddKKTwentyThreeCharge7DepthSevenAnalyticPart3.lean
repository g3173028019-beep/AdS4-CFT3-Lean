import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 7, radial 7, spin 2: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3
open MellinOddKKTwentyThreeSourceGrid (next7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_5_0 : strip next7 7 7 1 5 0 4=439820358532091624427874533/41900070337111964620253298688:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_6_0 : strip next7 7 7 1 6 0 3=56334493326257824610117925/25894062864583741066503520256:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_7_0 : strip next7 7 7 1 7 0 1=131388263703675/662870417647599616:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthSevenAnalyticPart3
