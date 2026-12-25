import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 7, radial 8, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2
open MellinOddKKTwentyThreeSourceGrid (next7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_2_6 : strip next7 7 8 0 2 6 1=7097010454875/1105790815536926425088:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_0 : strip next7 7 8 0 3 0 3=602901750522719027997875/747598959880236458104061952:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_3_3 : strip next7 7 8 0 3 3 3=-994700610419979545141/148771921419596573247012864:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_4_0 : strip next7 7 8 0 4 0 3=11266110883363495716663267125/20383939790224542237108090175488:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart2
