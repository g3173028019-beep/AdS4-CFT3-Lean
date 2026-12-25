import AdS4CFT3.MellinOddRRAllOddSecondShellBalance
import AdS4CFT3.MellinOddKKFirstRadialActualWaves
import AdS4CFT3.MellinOddKKAllSpinFirstInward
/-!
# Complete independent pure Einstein τ9 optical cut for every even spin

The original t/u nonlocal RR amplitude was independently
summed and projected. The actual τ7 spinning descendant
contributions at J and J+2 are subtracted with the true
physical Ward transfers. The remaining τ9 primary is
exactly the sum of the independent p=3 depth-one and
p=5 leading Einstein-square tree insertions, with their
actual free spinning Gram norms. This is not a scalar
sample, a fit, or a raw angular-spin comparison.
-/
namespace AdS4CFT3.MellinOddRRAllOddSecondShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer norm head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddKKFirstRadialPublishedFactor (X Y)
noncomputable section

theorem raw0_product (l:ℕ):rawSpin 0 (2*l)=prediction 0 l*absHead 0 (2*l):=by
  rw [MellinOddRRAllOddLowSpinExact.raw0,←MellinOddRROddSevenTreeNormalization.exact,
    MellinOddRROddSevenTreeNormalization.physical,MellinOddRRAllOddTreeCut.zero]
  unfold MellinOddRROddSevenTreeNormalization.absHead absHead MellinOddRRAllOddPrimaryRecurrence.norm
  ring

theorem first (l:ℕ):solve 0 l=prediction 0 l:=by
  rw [solve]
  simp only [Fin.sum_univ_zero,sub_zero]
  rw [raw0_product]
  exact mul_div_cancel_right₀ _ (head_pos 0 (2*l)).ne'

theorem source0 (l:ℕ):solve 0 l*absHead 0 (2*l)=rawSpin 0 (2*l):=by
  rw [first,raw0_product]

theorem upper (l:ℕ):absTransfer 0 (2*l) 1 (2*l)=absHead 0 (2*l)*X (7/2) (2*l:ℕ):=by
  unfold absTransfer absHead
  have H:=MellinOddKKAllSpinFirstInward.upper 3 l (by norm_num)
  norm_num only [Nat.cast_ofNat,MellinOddKKChargeReadout.a₀] at H
  rw [H]
  ring

theorem lower (l:ℕ):absTransfer 0 (2*(l+1)) 1 (2*l)=absHead 0 (2*(l+1))*Y (2*(l+1):ℕ):=by
  unfold absTransfer absHead
  have H:=MellinOddKKFirstRadialActualWaves.lower 3 0 l (by norm_num)
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  ring

theorem second_numerator (l:ℕ):solve 1 l*absHead 1 (2*l)=
    rawSpin 1 (2*l)-rawSpin 0 (2*l)*X (7/2) (2*l:ℕ)-
      rawSpin 0 (2*(l+1))*Y (2*(l+1):ℕ):=by
  rw [solve]
  simp only [Fin.sum_univ_one,Fin.val_zero,Nat.sub_zero,show 1+1=2 by decide,
    sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [upper,lower]
  have H:absHead 1 (2*l)≠0:=(head_pos 1 (2*l)).ne'
  rw [div_mul_cancel₀ _ H]
  rw [←mul_assoc,source0,←mul_assoc,source0]
  ring

theorem source_shift (l:ℕ):rawSpin 0 (2*(l+1))=
    rawSpin 0 (2*l)*MellinOddRRAllOddSecondShellBalance.shapeShift (2*l:ℕ):=by
  rw [MellinOddRRAllOddLowSpinExact.raw0,MellinOddRRAllOddLowSpinExact.raw0,
    show 2*(l+1)=2*l+2 by omega,MellinOddRRAllOddSecondShellBalance.shape_shift]
  ring

theorem second (l:ℕ):solve 1 l=prediction 1 l:=by
  have H:=second_numerator l
  rw [MellinOddRRAllOddLowSpinExact.raw1,source_shift] at H
  have E:rawSpin 0 (2*l)*
      MellinOddRRAllOddLowSpinExact.ratio (2*l:ℕ)-rawSpin 0 (2*l)*X (7/2) (2*l:ℕ)-
       rawSpin 0 (2*l)*MellinOddRRAllOddSecondShellBalance.shapeShift (2*l:ℕ)*Y (2*(l+1):ℕ)=
      rawSpin 0 (2*l)*
      (MellinOddRRAllOddSecondShellBalance.headRatio (2*l:ℕ)*
       MellinOddRRAllOddTreeRatio.ratio (2*l:ℕ)):=by
    have C:=MellinOddRRAllOddSecondShellBalance.balance (J:=((2*l:ℕ):ℚ)) (by positivity)
    push_cast at C ⊢
    rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring]
    linear_combination rawSpin 0 (2*l)*C
  rw [E,raw0_product] at H
  apply (mul_right_cancel₀ (head_pos 1 (2*l)).ne')
  rw [H,MellinOddRRAllOddTreeRatio.actual,MellinOddRRAllOddSecondShellBalance.head_ratio]
  ring

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l:=by
  rw [MellinOddRRAllOddPrimaryRecurrence.inferred g E 0 l,
    MellinOddRRAllOddPrimaryRecurrence.inferred g E 1 l]
  exact ⟨first l,second l⟩

#print axioms second
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddSecondShellOptical
