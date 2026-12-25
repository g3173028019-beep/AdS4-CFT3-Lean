import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryData
/-!
# Original q4 physical absolute residue, all even spins p3

The direct projected physical recurrence is attached to all
fourteen independently evaluated physical ancestor transfers,
with the true weight factors. This establishes the actual
residue without assuming its final rational simplification.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

theorem source4 (l:ℕ):exactSource 3 4 l=weight (7/2) (2*l)*raw (2*l:ℕ):=by
  rw [MellinOddKKFourthRadialClosedSource.actual (by norm_num:1<(3:ℚ))]
  have E:a₀ (3:ℚ)=7/2:=by norm_num [a₀]
  have T:=MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(7/2:ℚ)) (2*l) 4
  norm_num only [Nat.cast_ofNat] at T
  rw [E,show (7/2:ℚ)+4=15/2 by norm_num,T]
  unfold raw
  ring

theorem oldHead (i l:ℕ) (H:i≤3):spectrum 3 i l*head₀ 3 i (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact MellinOddRRAllOddChargeThreeThirdActual.head0 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head1 l
  · exact MellinOddRRAllOddChargeThreeThirdActual.head2 l
  · rw [MellinOddRRAllOddChargeThreeThirdActual.actualClosed]
    exact div_mul_cancel₀ _ (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 3 (2*l)).ne'

theorem actualTransfer (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    transfer 3 i (2*(l+k)) (4-i) (2*l)=head₀ 3 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  interval_cases i
  · interval_cases k
    · simpa [wave] using MellinOddKKFourthRadialChargeThreeAllWaves.zero l
    · simpa only [wave,Nat.add_sub_cancel] using MellinOddKKFourthRadialChargeThreeAllWaves.one (l+1) (by omega)
    · simpa only [wave,Nat.add_sub_cancel] using MellinOddKKFourthRadialChargeThreeAllWaves.two (l+2) (by omega)
    · simpa only [wave,Nat.add_sub_cancel] using MellinOddKKFourthRadialChargeThreeAllWaves.three (l+3) (by omega)
    · simpa only [wave,Nat.add_sub_cancel] using MellinOddKKFourthRadialChargeThreeAllWaves.four (l+4) (by omega)
  · interval_cases k
    · have T:=factored 3 1 (l+0) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same3 3 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 1 (l+1) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next3 3 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 1 (l+2) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [third3 3 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 1 (l+3) 3 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [fourth3 3 1 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
  · interval_cases k
    · have T:=factored 3 2 (l+0) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same2 3 2 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 2 (l+1) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next2 3 2 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 2 (l+2) 2 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [third2 3 2 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
  · interval_cases k
    · have T:=factored 3 3 (l+0) 1 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [same1 3 3 l (by norm_num)] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm
    · have T:=factored 3 3 (l+1) 1 l (by norm_num)
      norm_num only [Nat.cast_ofNat,Nat.add_zero] at T
      rw [next1 3 3 l] at T
      norm_num only [a₀,Nat.cast_ofNat,Nat.cast_one,show ((3:ℚ)+4)/2=7/2 by norm_num] at T
      simpa [wave, mul_comm] using T.symm

theorem ancestor_contribution (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    entry 3 4 l i (l+k)=weight (7/2) (2*l)*ancestor (2*l:ℕ) i k:=by
  unfold entry ancestor
  norm_num only [Nat.cast_ofNat]
  rw [actualTransfer i k l I K,←mul_assoc,oldHead i (l+k) I]
  rw [show 2*(l+k)=2*l+2*k by omega,
    MellinOddKKRelativeWeightShiftProducts.spin (by norm_num:0<(7/2:ℚ)) (2*l) k]
  push_cast
  ring

theorem actualResidual (l:ℕ):
    spectrum 3 4 l=weight (7/2) (2*l)*residue (2*l:ℕ)/head₀ 3 4 (2*l):=by
  have H:=MellinOddKKClosedProjectedRecurrence.physical 3 4 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H,source4]
  have E:(∑i∈range 4,∑k∈range (4-i+1),entry 3 4 l i (l+k))=
      weight (7/2) (2*l)*(∑i∈range 4,∑k∈range (4-i+1),ancestor (2*l:ℕ) i k):=by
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
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryActual
