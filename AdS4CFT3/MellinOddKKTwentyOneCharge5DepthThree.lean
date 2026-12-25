import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! Original τ=21 Ward equation for odd external charge 5, radial order 3,
spin 10, with the entire allowed conformal ancestry and analytic angular support. -/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge5DepthThree
open MellinOddKKTwentyOneSourceGrid (grid5 row5)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000
theorem original : MellinOddKKHigherRowCertificate.trial grid5 5 3 5=row5 3:=by
  rw [MellinOddKKFastWardFiniteBand.source]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge5DepthThree
