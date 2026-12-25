import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
/-! Exact original earlier absolute primary heads, p=7. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem oldHead (i l:ℕ) (I:i≤3):spectrum 7 i l*head₀ 7 i (2*l)=weight (11/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 7 l (by norm_num)
    norm_num only [a₀,Nat.cast_ofNat,show ((7:ℚ)+4)/2=11/2 by norm_num] at E
    simpa only [older,mul_one] using E
  · have E:=MellinOddKKSecondRadialActualAncestors.firstHead 7 l (by norm_num)
    norm_num only [a₀,Nat.cast_ofNat,show ((7:ℚ)+4)/2=11/2 by norm_num] at E
    simpa only [older] using E
  · have E:=MellinOddKKThirdRadialActualDirect.head2 7 l (by norm_num) MellinOddRRAllOddChargeSevenThirdTree.reduction
    norm_num only [a₀,Nat.cast_ofNat,show ((7:ℚ)+4)/2=11/2 by norm_num] at E
    simpa only [older] using E
  · rw [MellinOddRRAllOddChargeSevenThirdTree.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(7:ℚ)) 3 (2*l)).ne'

#print axioms oldHead
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
