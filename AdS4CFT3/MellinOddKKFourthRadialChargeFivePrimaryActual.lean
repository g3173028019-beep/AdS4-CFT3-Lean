import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActualSource
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
/-!
# Actual original charge-5, inward-4 physical absolute residue

The original projected physical recurrence attaches every
independently verified Ward ancestor, at its true shifted spin.
No primary value at this inward order is assumed.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeFivePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

theorem oldHead (i l:ℕ) (H:i≤3):spectrum 5 i l*head₀ 5 i (2*l)=weight (9/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 5 l (by norm_num)
    norm_num [a₀] at E ⊢
    simpa [older] using E
  · have E:=MellinOddKKSecondRadialActualAncestors.firstHead 5 l (by norm_num)
    norm_num [a₀] at E
    simpa [older] using E
  · have E:=MellinOddKKThirdRadialActualDirect.head2 5 l (by norm_num) MellinOddRRAllOddChargeFiveThirdTree.reduction
    norm_num [a₀] at E
    simpa [older] using E
  · rw [MellinOddRRAllOddChargeFiveThirdTree.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 3 (2*l)).ne'

theorem actualTransfer (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    transfer 5 i (2*(l+k)) (4-i) (2*l)=head₀ 5 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  interval_cases i
  · have T:=MellinOddKKFourthRadialChargeFiveAllWaves.actual 5 0 (l+k) k (by norm_num) (by norm_num [a₀]) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at T
    -- Match the exact independently computed physical wave family.
    interval_cases k <;> simpa [wave] using T
  · interval_cases k
    · have T:=factored 5 1 (l+0) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same3 5 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 1 (l+1) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next3 5 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 1 (l+2) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [third3 5 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 1 (l+3) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [fourth3 5 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
  · interval_cases k
    · have T:=factored 5 2 (l+0) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same2 5 2 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 2 (l+1) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next2 5 2 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 2 (l+2) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [third2 5 2 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
  · interval_cases k
    · have T:=factored 5 3 (l+0) 1 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same1 5 3 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm
    · have T:=factored 5 3 (l+1) 1 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next1 5 3 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((5:ℚ)+4)/2=9/2 by norm_num] at T
      simpa [wave,mul_comm] using T.symm

theorem ancestor_contribution (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    entry 5 4 l i (l+k)=weight (9/2) (2*l)*ancestor (2*l:ℕ) i k:=by
  unfold entry ancestor
  norm_num only [Nat.cast_ofNat]
  rw [actualTransfer i k l I K,←mul_assoc,oldHead i (l+k) I]
  rw [show 2*(l+k)=2*l+2*k by omega,
    MellinOddKKRelativeWeightShiftProducts.spin (by norm_num:0<(9/2:ℚ)) (2*l) k]
  push_cast
  ring

theorem actualResidual (l:ℕ):
    spectrum 5 4 l=weight (9/2) (2*l)*residue (2*l:ℕ)/head₀ 5 4 (2*l):=by
  have H:=MellinOddKKClosedProjectedRecurrence.physical 5 4 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H,source]
  have E:(∑i∈range 4,∑k∈range (4-i+1),entry 5 4 l i (l+k))=
      weight (9/2) (2*l)*(∑i∈range 4,∑k∈range (4-i+1),ancestor (2*l:ℕ) i k):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    exact ancestor_contribution i k l (by have:=mem_range.mp hi;omega) (by have:=mem_range.mp hk;omega)
  rw [E]
  unfold residue
  ring

#print axioms actualResidual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
