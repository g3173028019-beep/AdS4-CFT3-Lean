import AdS4CFT3.MellinOddKKCompactDegreeCircuit
/-! # Charge-polynomial degree and last pole of the spin-ten leading primary residual -/
namespace AdS4CFT3.MellinOddKKFifthSpinTenLedger
open MellinOddKKCompactDegreeCircuit (residual)
open MellinOddKKHigherRowCertificate (eqn)
open MellinOddKKFifthTriangle (model)
set_option maxHeartbeats 80000000
set_option maxRecDepth 250000
theorem budget:(residual model 0 5).cap=53 ∧ MellinChargeRayCertificate.boundary (residual model 0 5)≤1:=by
  constructor
  · change (residual model 0 5).cap=53
    decide +kernel
  · change MellinChargeRayCertificate.boundary (residual model 0 5)≤1
    decide +kernel
#print axioms budget
end AdS4CFT3.MellinOddKKFifthSpinTenLedger
