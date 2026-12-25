import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! New physical charge-3 radial level 2, including the actual four-leg descendant tower. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Level2
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid3 3 2 7=row3 2:=by
  rw [MellinOddKKFastWardFiniteBand.source]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP3Level2
