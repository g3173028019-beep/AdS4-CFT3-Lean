import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 3, radial 7, spin 4: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2
open MellinOddKKTwentyOneSourceGrid (grid3)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_2_3 : strip grid3 3 7 2 2 3 3=-18834314210780462920774515/193073035084978456848490299392:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_6 : strip grid3 3 7 2 2 6 2=-63226325104792465/112520522097060256677888:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip grid3 3 7 2 3 0 3=498658968813655353032335/47912338542074914844704768:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip grid3 3 7 2 3 3 3=2661891609412532257401085/6564483192889267532848670179328:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthSevenAnalyticPart2
