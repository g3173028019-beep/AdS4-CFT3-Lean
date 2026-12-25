import AdS4CFT3.MellinOddRRAllOddThirdShellBalance
import AdS4CFT3.MellinOddRRAllOddSecondShellOptical
import AdS4CFT3.MellinOddKKSecondRadialActualAncestors
/-!
# Independent third odd pure Einstein-square cut: all even spins

At twist eleven there are three genuine depth-two ancestors and
two genuine depth-one ancestors. The already independently
matched twist-seven and twist-nine primary rows enter with their
actual physical Ward coefficients. The third shell is not obtained
by simply identifying a raw angular spin with a primary.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddSecondShellOptical (source0 source_shift second raw0_product)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
noncomputable section

theorem source1 (l:ℕ):solve 1 l*absHead 1 (2*l)=rawSpin 0 (2*l)*deltaOne (2*l:ℕ):=by
  rw [second,MellinOddRRAllOddTreeRatio.actual,MellinOddRRAllOddSecondShellBalance.head_ratio,raw0_product,
    ←MellinOddRRAllOddThirdShellData.delta_one _ (by positivity)]
  ring

theorem depthTwoSame (l:ℕ):absTransfer 0 (2*l) 2 (2*l)=absHead 0 (2*l)*highest (7/2) (2*l:ℕ):=by
  have H:=MellinOddKKSecondRadialClippedHighest.actual 3 0 l (by norm_num)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀] at H
  unfold absTransfer absHead
  rw [H]
  ring

theorem depthTwoNext (l:ℕ):absTransfer 0 (2*(l+1)) 2 (2*l)=
    absHead 0 (2*(l+1))*middle (7/2) (2*(l+1):ℕ):=by
  have T:transfer 3 0 (2*(l+1)) 2 (2*l)=head₀ 3 0 (2*(l+1))*middle (7/2) (2*(l+1):ℕ):=by
    cases l with
    | zero=>simpa [a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] using MellinOddKKSecondRadialClippedMiddle.actual 3 0 (by norm_num)
    | succ l=>simpa only [Nat.cast_ofNat,Nat.add_sub_cancel,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] using
        MellinOddKKSecondRadialActualMiddle.actual 3 0 (l+1+1) (by norm_num) (by omega)
  unfold absTransfer absHead
  rw [T]
  ring

theorem depthTwoThird (l:ℕ):absTransfer 0 (2*(l+2)) 2 (2*l)=
    absHead 0 (2*(l+2))*lowest (2*(l+2):ℕ):=by
  have T:=MellinOddKKSecondRadialActualLowest.actual 3 0 (l+2) (by norm_num) (by omega)
  rw [Nat.add_sub_cancel] at T
  norm_num only [Nat.cast_ofNat] at T
  unfold absTransfer absHead
  rw [T]
  ring

theorem depthOneSame (l:ℕ):absTransfer 1 (2*l) 1 (2*l)=absHead 1 (2*l)*X (9/2) (2*l:ℕ):=by
  have T:transfer 3 1 (2*l) 1 (2*l)=head₀ 3 1 (2*l)*X (9/2) (2*l:ℕ):=by
    cases l with
    | zero=>simpa [a₀,show ((3:ℚ)+4)/2+1=9/2 by norm_num] using MellinOddKKFirstRadialScalarTransfer.actual 3 1 (by norm_num)
    | succ l=>simpa only [Nat.cast_one,Nat.cast_ofNat,a₀,show ((3:ℚ)+4)/2+1=9/2 by norm_num] using MellinOddKKFirstRadialActualWaves.upper 3 1 l (by norm_num)
  unfold absTransfer absHead
  rw [T]
  ring

theorem depthOneNext (l:ℕ):absTransfer 1 (2*(l+1)) 1 (2*l)=
    absHead 1 (2*(l+1))*Y (2*(l+1):ℕ):=by
  have T:=MellinOddKKFirstRadialActualWaves.lower 3 1 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at T
  unfold absTransfer absHead
  rw [T]
  ring

theorem numerator (l:ℕ):solve 2 l*absHead 2 (2*l)=
    rawSpin 2 (2*l)-rawSpin 0 (2*l)*highest (7/2) (2*l:ℕ)-
      rawSpin 0 (2*(l+1))*middle (7/2) (2*(l+1):ℕ)-
      rawSpin 0 (2*(l+2))*lowest (2*(l+2):ℕ)-
      rawSpin 0 (2*l)*deltaOne (2*l:ℕ)*X (9/2) (2*l:ℕ)-
      rawSpin 0 (2*(l+1))*deltaOne (2*(l+1):ℕ)*Y (2*(l+1):ℕ):=by
  rw [solve]
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.sub_zero,show 2+1=3 by decide,
    show 2-1=1 by decide,show 1+1=2 by decide,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [depthTwoSame,depthTwoNext,depthTwoThird,depthOneSame,depthOneNext]
  rw [div_mul_cancel₀ _ (head_pos 2 (2*l)).ne']
  simp only [←mul_assoc,source0,source1]
  ring

theorem third (l:ℕ):solve 2 l=prediction 2 l:=by
  have H:=numerator l
  rw [MellinOddRRAllOddThirdRawRatio.exact,show l+2=l+1+1 by omega,source_shift (l+1),source_shift l] at H
  have E:=MellinOddRRAllOddThirdShellBalance.balance (J:=((2*l:ℕ):ℚ)) (by positivity)
  push_cast at E H
  rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring,
    show (2:ℚ)*((l:ℚ)+1+1)=2*l+4 by ring] at H
  have C:=congrArg (fun x:ℚ=>rawSpin 0 (2*l)*x) E
  have G:solve 2 l*absHead 2 (2*l)=rawSpin 0 (2*l)*
      (MellinOddRRAllOddChargeThreeSecondTree.headRatio (2*l:ℕ)*
        MellinOddRRAllOddThirdTreeRatio.ratio (2*l:ℕ)):=by
    push_cast
    linear_combination H+C
  rw [raw0_product] at G
  apply mul_right_cancel₀ (head_pos 2 (2*l)).ne'
  rw [G,MellinOddRRAllOddThirdTreeRatio.actual,MellinOddRRAllOddChargeThreeSecondTree.abs_heads]
  ring

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l:=by
  exact ⟨(MellinOddRRAllOddSecondShellOptical.physical g E l).1,
    (MellinOddRRAllOddSecondShellOptical.physical g E l).2,
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 2 l).trans (third l)⟩

#print axioms third
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddThirdShellOptical
