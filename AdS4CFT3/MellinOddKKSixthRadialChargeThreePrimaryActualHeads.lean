import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActualHead4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActualHead5
/-! Exact original earlier absolute primary heads, p=3. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

theorem oldHead (i l:ℕ) (I:i≤5):spectrum 3 i l*head₀ 3 i (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact MellinOddRRAllOddChargeThreeThirdActual.head0 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head1 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head2 l
  · rw [MellinOddRRAllOddChargeThreeThirdActual.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 3 (2*l)).ne'
  · exact oldHead4 l
  · exact oldHead5 l

#print axioms oldHead
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
