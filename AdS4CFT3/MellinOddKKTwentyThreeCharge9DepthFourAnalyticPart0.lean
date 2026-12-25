import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 9, radial 4, spin 6: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0
open MellinOddKKTwentyThreeSourceGrid (next9)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip next9 9 4 3 0 0 3=881126094603083111751/125909914347791974400:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_3 : strip next9 9 4 3 0 3 3=14514594511264185250354335/299994078566118116909121536:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_0_6 : strip next9 9 4 3 0 6 2=747418181712851/9144277568399081472:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip next9 9 4 3 1 0 7=4544997838389289046049792053971/245473670342334345857571225600:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip next9 9 4 3 2 0 6=8889130281118457640944871479/469806067640831283937935360:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthFourAnalyticPart0
