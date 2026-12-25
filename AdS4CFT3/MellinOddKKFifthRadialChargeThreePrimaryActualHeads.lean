import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualSource
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualHead4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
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

theorem oldHead (i l:ℕ) (H:i≤4):spectrum 3 i l*head₀ 3 i (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact MellinOddRRAllOddChargeThreeThirdActual.head0 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head1 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head2 l
  · rw [MellinOddRRAllOddChargeThreeThirdActual.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 3 (2*l)).ne'
  · exact oldHead4 l

#print axioms oldHead

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
