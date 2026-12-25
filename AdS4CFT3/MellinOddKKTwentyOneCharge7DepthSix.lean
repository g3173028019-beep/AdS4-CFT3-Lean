import AdS4CFT3.MellinOddKKFastWardFiniteBand
import AdS4CFT3.MellinOddKKTwentyOneSourceGrid
/-! Original τ=21 Ward equation for odd external charge 7, radial order 6,
spin 2, with the entire allowed conformal ancestry and analytic angular support. -/
namespace AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSix
open MellinOddKKTwentyOneSourceGrid (grid7 row7)
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000
theorem original : MellinOddKKHigherRowCertificate.trial grid7 7 6 1=row7 6:=by
  rw [MellinOddKKFastWardFiniteBand.source]
  decide +kernel
end AdS4CFT3.MellinOddKKTwentyOneCharge7DepthSix
