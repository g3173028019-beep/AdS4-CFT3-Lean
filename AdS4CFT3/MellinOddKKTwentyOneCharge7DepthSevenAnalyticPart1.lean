import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-!
# Physical τ=21, charge 7, radial 7, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1
open MellinOddKKTwentyOneSourceGrid (grid7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_1_3 : strip grid7 7 7 0 1 3 3=-295243709113312899791/7405106493861127054688256:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_6 : strip grid7 7 7 0 1 6 1=150065575/6560785882939392:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip grid7 7 7 0 2 0 3=10377316260328209240811/4162167174374759143047168:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_3 : strip grid7 7 7 0 2 3 3=-99892519150124221/3683286823545862094848:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSevenAnalyticPart1
