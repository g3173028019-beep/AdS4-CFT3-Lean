import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! Original τ=21 Ward equation for odd external charge 3, radial order 3,
spin 12, with the entire allowed conformal ancestry and analytic angular support. -/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge3DepthThree
open MellinOddKKTwentyOneSourceGrid (grid3 row3)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000
theorem original : MellinOddKKHigherRowCertificate.trial grid3 3 3 6=row3 3:=by
  rw [MellinOddKKFastWardFiniteBand.source]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge3DepthThree
