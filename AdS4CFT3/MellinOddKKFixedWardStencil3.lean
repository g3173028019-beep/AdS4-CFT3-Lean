import AdS4CFT3.MellinOddKKSixthAnchorRecovery
import AdS4CFT3.MellinOddKKSeventhInwardCharge3
import AdS4CFT3.MellinOddKKSixthFullCharge5
import AdS4CFT3.MellinOddKKSeventhStaggeredReadout
/-!
# Actual seven-step scalar finite difference at shell b=0
The top two coefficients are independently projected at different
physical charges p=3 and p=5, rather than read off a common-charge
candidate. The earlier five primaries carry their own shifted charges.
The old checkpoint45 inputs are the only upstream assumptions.
This exact finite difference is not the continuum seventh derivative.
-/
namespace AdS4CFT3.MellinOddKKFixedWardStencil3
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSeventhStaggeredReadout (realize cft)
theorem shell (archive:∀p:ℚ,1<p→Archive p):cft 0=70623526109184/1920672325 :=by
  have upper:=MellinOddKKSeventhInwardCharge3.scalar_weight (MellinOddKKSixthAnchorRecovery.small (archive 3 (by norm_num)))
  have adjacent:=MellinOddKKSixthFullCharge5.scalar (archive 5 (by norm_num))
  have low (k j:ℕ) (d:j≤5):spectrum (oddCharge k) j 0=MellinOddKKFifthTriangle.table (oddCharge k) j 0:=by
    have reg:1<oddCharge k:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) k]
    exact (archive _ reg).lower j 0 (by omega)
  apply (realize (b:=0) _ _ low).trans MellinOddKKSeventhStaggeredReadout.p3_readout
  · rw [show oddCharge 0=3 by norm_num [oddCharge]];exact upper
  · rw [show oddCharge (0+1)=5 by norm_num [oddCharge]];exact adjacent
#print axioms shell
end AdS4CFT3.MellinOddKKFixedWardStencil3
