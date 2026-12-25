import AdS4CFT3.MellinOddKKReducedWardProjection
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! New physical charge-3 radial level 1, including the actual four-leg descendant tower. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP3Level1
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid3 3 1 8=row3 1:=by
  rw [MellinOddKKReducedWardProjection.actual]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP3Level1
