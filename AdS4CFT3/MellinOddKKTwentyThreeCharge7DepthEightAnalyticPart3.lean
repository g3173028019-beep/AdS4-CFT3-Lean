import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 7, radial 8, spin 0: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3
open MellinOddKKTwentyThreeSourceGrid (next7)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_4_3 : strip next7 7 8 0 4 3 2=-16009388668964155/9917561376846808875008:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_5_0 : strip next7 7 8 0 5 0 4=22620602862632183682762725/89440534758065924477848387584:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_6_0 : strip next7 7 8 0 6 0 3=972229001322207287789815/12947031432291870533251760128:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_7_0 : strip next7 7 8 0 7 0 2=67988624608108576625/5177431924403573926920192:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge7DepthEightAnalyticPart3
