import AdS4CFT3.MellinOddKKFifthPrefixGeometry
/-! # First nontrivial charge node for the spin-six second radial residual -/
namespace AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
open MellinOddKKCertifiedRowPrefix (meshPoint)
open MellinOddKKFifthTriangle (table)
set_option maxHeartbeats 45000000
set_option maxRecDepth 180000
theorem checked:meshPoint table 2 3 0:=by decide +kernel
#print axioms checked
end AdS4CFT3.MellinOddKKFifthSpinSixNodeTwo
