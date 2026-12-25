import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
import AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
/-!
# Actual original charge-3, inward-5 physical absolute residue

The original projected physical recurrence attaches every
independently verified Ward ancestor, at its true shifted spin.
No primary value at this inward order is assumed.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFifthRadialChargeThreePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKFourthRadialChargeFivePrimaryData.wave

theorem transfer4 (k l:ℕ) (K:k≤1):
    transfer 3 4 (2*(l+k)) 1 (2*l)=head₀ 3 4 (2*(l+k))*wave (2*(l+k):ℕ) 4 k:=by
  have T:transfer 5 3 (2*(l+k)) 1 (2*l)=head₀ 5 3 (2*(l+k))*MellinOddKKFourthRadialChargeFivePrimaryData.wave (2*(l+k):ℕ) 3 k:=
    MellinOddKKFourthRadialChargeFivePrimaryActual.actualTransfer 3 k l (by omega) (by omega)
  have A:a₀ (3:ℚ)+(4:ℕ)=a₀ (5:ℚ)+(3:ℕ):=by norm_num [a₀]
  exact MellinOddKKPhysicalTransferSameParameter.actual 3 4 5 3 (l+k) 1 (2*l)
    (by norm_num) (by norm_num) (by omega) A (MellinOddKKFourthRadialChargeFivePrimaryData.wave (2*(l+k):ℕ) 3 k) T

#print axioms transfer4

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
