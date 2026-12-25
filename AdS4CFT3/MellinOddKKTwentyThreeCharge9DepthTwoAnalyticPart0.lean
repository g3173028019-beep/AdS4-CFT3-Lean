import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyThreeSourceGrid
/-!
# Physical τ=23, charge 9, radial 2, spin 10: fixed ancestral trace segment
Only the indicated physical strip is reduced. The all-depth
Barnes/Mack angular identity and exact support were proved before
computing these new source contributions. No old node sampled again.
-/
namespace AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0
open MellinOddKKTwentyThreeSourceGrid (next9)
open MellinOddKKIndividualTraceStrips (strip)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000

theorem strip_0_0 : strip next9 9 2 5 0 0 8=25249945906812174852413156471/428771313069706982845317120:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_1_0 : strip next9 9 2 5 1 0 7=9094552928054625914885/101999037288686813184:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel

theorem strip_2_0 : strip next9 9 2 5 2 0 5=107555420269580994944915/3102991120782363459584:=by
  rw [MellinOddKKFastWardFiniteBand.old_strip]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyThreeCharge9DepthTwoAnalyticPart0
