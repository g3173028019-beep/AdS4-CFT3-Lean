import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActualHead4
/-! Exact original earlier absolute primary heads, p=5. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

theorem oldHead (i l:ℕ) (I:i≤4):spectrum 5 i l*head₀ 5 i (2*l)=weight (9/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 5 l (by norm_num)
    norm_num only [a₀,Nat.cast_ofNat,show ((5:ℚ)+4)/2=9/2 by norm_num] at E
    simpa only [older,mul_one] using E
  · have E:=MellinOddKKSecondRadialActualAncestors.firstHead 5 l (by norm_num)
    norm_num only [a₀,Nat.cast_ofNat,show ((5:ℚ)+4)/2=9/2 by norm_num] at E
    simpa only [older] using E
  · have E:=MellinOddKKThirdRadialActualDirect.head2 5 l (by norm_num) MellinOddRRAllOddChargeFiveThirdTree.reduction
    norm_num only [a₀,Nat.cast_ofNat,show ((5:ℚ)+4)/2=9/2 by norm_num] at E
    simpa only [older] using E
  · rw [MellinOddRRAllOddChargeFiveThirdTree.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 3 (2*l)).ne'
  · exact oldHead4 l

#print axioms oldHead
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
