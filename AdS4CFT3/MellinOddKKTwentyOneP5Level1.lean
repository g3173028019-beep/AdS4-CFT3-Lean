import AdS4CFT3.MellinOddKKReducedWardProjection
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! New physical charge-5 radial level 1, including the actual four-leg descendant tower. -/
namespace AdS4CFT3.MellinOddKKTwentyOneP5Level1
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
set_option maxHeartbeats 40000000
set_option maxRecDepth 130000
theorem measured : MellinOddKKHigherRowCertificate.trial grid5 5 1 7=row5 1:=by
  rw [MellinOddKKReducedWardProjection.actual]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneP5Level1
