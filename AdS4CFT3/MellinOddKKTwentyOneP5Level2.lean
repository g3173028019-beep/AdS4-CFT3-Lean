import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! New physical charge-5 radial level 2, including the actual four-leg descendant tower. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Level2
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid5 5 2 6=row5 2:=by
  rw [MellinOddKKFastWardFiniteBand.source]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP5Level2
