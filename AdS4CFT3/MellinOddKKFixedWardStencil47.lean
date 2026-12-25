import AdS4CFT3.MellinOddKKSixthAnchorRecovery
import AdS4CFT3.MellinOddKKSeventhInwardCharge47
import AdS4CFT3.MellinOddKKSixthFullCharge49
import AdS4CFT3.MellinOddKKSeventhStaggeredReadout
/-!
# Actual seven-step scalar finite difference at shell b=22
The top two coefficients are independently projected at different
physical charges p=47 and p=49, rather than read off a common-charge
candidate. The earlier five primaries carry their own shifted charges.
The old checkpoint45 inputs are the only upstream assumptions.
This exact finite difference is not the continuum seventh derivative.
-/
namespace AdS4CFT3.MellinOddKKFixedWardStencil47
open MellinOddKKSixthFiniteSource (Archive)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKSeventhStaggeredReadout (realize cft)
theorem shell (archive:∀p:ℚ,1<p→Archive p):cft 22=55125608324735352832/32116011589203003 :=by
  have upper:=MellinOddKKSeventhInwardCharge47.scalar_weight (MellinOddKKSixthAnchorRecovery.far (archive 47 (by norm_num)))
  have adjacent:=MellinOddKKSixthFullCharge49.scalar (archive 49 (by norm_num))
  have low (k j:ℕ) (d:j≤5):spectrum (oddCharge k) j 0=MellinOddKKFifthTriangle.table (oddCharge k) j 0:=by
    have reg:1<oddCharge k:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) k]
    exact (archive _ reg).lower j 0 (by omega)
  apply (realize (b:=22) _ _ low).trans MellinOddKKSeventhStaggeredReadout.p47_readout
  · rw [show oddCharge 22=47 by norm_num [oddCharge]];exact upper
  · rw [show oddCharge (22+1)=49 by norm_num [oddCharge]];exact adjacent
#print axioms shell
end AdS4CFT3.MellinOddKKFixedWardStencil47
