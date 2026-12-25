import AdS4CFT3.MellinOddKKFourthTriangle
/-!
# Pole covers of all five quartic-diagonal residuals

Despite many constituent radial and angular denominators, all poles
of the certified residual are at or below p=1. The largest numerator
degree bound is 56, so 57 distinct inputs at *that* cell suffice.
This ledger is computed before testing the candidate residuals.
-/
namespace AdS4CFT3.MellinOddKKFourthDegreeLedger
open MellinOddKKHigherRowCertificate (eqn)
open MellinOddKKFourthTriangle (model)
open MellinChargeRayCertificate (boundary)
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000

def cap:ℕ→ℕ|0=>41|1=>53|2=>56|3=>55|4=>54|_=>0
def Entry (q l:ℕ):Prop:=(eqn model q l).cap=cap q ∧ boundary (eqn model q l)≤1
instance (q l:ℕ):Decidable (Entry q l):=inferInstanceAs (Decidable (_∧_))
theorem angular:Entry 0 4:=by decide +kernel
theorem first:Entry 1 3:=by decide +kernel
theorem second:Entry 2 2:=by decide +kernel
theorem third:Entry 3 1:=by decide +kernel
theorem fourth:Entry 4 0:=by decide +kernel

theorem ledger {q l:ℕ} (d:q+l=4):Entry q l := by
  rcases q with _|_|_|_|_|q
  · obtain rfl:l=4:=by omega
    exact angular
  · obtain rfl:l=3:=by omega
    exact first
  · obtain rfl:l=2:=by omega
    exact second
  · obtain rfl:l=1:=by omega
    exact third
  · obtain rfl:l=0:=by omega
    exact fourth
  · omega

end AdS4CFT3.MellinOddKKFourthDegreeLedger
