import AdS4CFT3.MellinOddRRAllOddFourthShellBalance
import AdS4CFT3.MellinOddRRAllOddFourthTreeRatio
import AdS4CFT3.MellinOddRRAllOddThirdShellOptical
import AdS4CFT3.MellinOddKKThirdRadialRelativeClosed
/-!
# Independent τ13 pure Einstein-square optical cut, all even spins

The actual original RR raw shell has a five-pole closed spin ratio.
Its nine physical ancestors come from the independently matched
twist seven, nine and eleven primary rows, and the true original
physical relative Ward transfer. The residual is compared with
the four independent mixed tree charges and spinning free norms.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSecondShellOptical (source0 source_shift raw0_product)
open MellinOddRRAllOddThirdShellOptical (source1 third)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData
open MellinOddKKRelativePhysicalTransfer (relative factored)
open MellinOddKKThirdRadialRelativeClosed
open MellinOddKKChargeReadout (a₀)
noncomputable section

theorem source2 (l:ℕ):solve 2 l*absHead 2 (2*l)=rawSpin 0 (2*l)*deltaTwo (2*l:ℕ):=by
  rw [third,MellinOddRRAllOddThirdTreeRatio.actual,MellinOddRRAllOddChargeThreeSecondTree.abs_heads,
    raw0_product,←delta_two (by positivity:0≤((2*l:ℕ):ℚ))]
  ring

theorem sourceShift2 (l:ℕ):rawSpin 0 (2*(l+2))=
    rawSpin 0 (2*l)*shapeShift (2*l:ℕ)*shapeShift ((2*l:ℕ)+2):=by
  rw [show l+2=l+1+1 by omega,source_shift (l+1),source_shift l]
  push_cast
  rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring]

theorem sourceShift3 (l:ℕ):rawSpin 0 (2*(l+3))=
    rawSpin 0 (2*l)*shapeShift (2*l:ℕ)*shapeShift ((2*l:ℕ)+2)*shapeShift ((2*l:ℕ)+4):=by
  rw [show l+3=l+2+1 by omega,source_shift (l+2),sourceShift2 l]
  push_cast
  rw [show (2:ℚ)*((l:ℚ)+2)=2*l+4 by ring]

theorem transferRelative (i j d l:ℕ):absTransfer i (2*j) d (2*l)=
    absHead i (2*j)*relative 3 i j d l:=by
  unfold absTransfer absHead
  have T:=factored 3 i j d l (by norm_num)
  norm_num only [Nat.cast_ofNat] at T
  rw [←T]
  ring

theorem contribution1 (l:ℕ):
    solve 0 l*absTransfer 0 (2*l) 3 (2*l)=
      rawSpin 0 (2*l)*term1 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source0,same3 3 0 l (by norm_num)]
  unfold term1
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+0)=2*l+0 by ring])
  all_goals ring

theorem contribution2 (l:ℕ):
    solve 0 (l+1)*absTransfer 0 (2*(l+1)) 3 (2*l)=
      rawSpin 0 (2*l)*term2 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source0,next3 3 0 l (by norm_num),source_shift]
  unfold term2
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring])
  all_goals ring

theorem contribution3 (l:ℕ):
    solve 0 (l+2)*absTransfer 0 (2*(l+2)) 3 (2*l)=
      rawSpin 0 (2*l)*term3 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source0,third3 3 0 l (by norm_num),sourceShift2]
  unfold term3
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+2)=2*l+4 by ring])
  all_goals ring

theorem contribution4 (l:ℕ):
    solve 0 (l+3)*absTransfer 0 (2*(l+3)) 3 (2*l)=
      rawSpin 0 (2*l)*term4 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source0,fourth3 3 0 l (by norm_num),sourceShift3]
  unfold term4
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+3)=2*l+6 by ring])
  all_goals ring

theorem contribution5 (l:ℕ):
    solve 1 l*absTransfer 1 (2*l) 2 (2*l)=
      rawSpin 0 (2*l)*term5 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source1,same2 3 1 l (by norm_num)]
  unfold term5
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+0)=2*l+0 by ring])
  all_goals ring

theorem contribution6 (l:ℕ):
    solve 1 (l+1)*absTransfer 1 (2*(l+1)) 2 (2*l)=
      rawSpin 0 (2*l)*term6 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source1,next2 3 1 l,source_shift]
  unfold term6
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring])
  all_goals ring

theorem contribution7 (l:ℕ):
    solve 1 (l+2)*absTransfer 1 (2*(l+2)) 2 (2*l)=
      rawSpin 0 (2*l)*term7 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source1,third2 3 1 l,sourceShift2]
  unfold term7
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+2)=2*l+4 by ring])
  all_goals ring

theorem contribution8 (l:ℕ):
    solve 2 l*absTransfer 2 (2*l) 1 (2*l)=
      rawSpin 0 (2*l)*term8 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source2,same1 3 2 l (by norm_num)]
  unfold term8
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+0)=2*l+0 by ring])
  all_goals ring

theorem contribution9 (l:ℕ):
    solve 2 (l+1)*absTransfer 2 (2*(l+1)) 1 (2*l)=
      rawSpin 0 (2*l)*term9 (2*l:ℕ):=by
  rw [transferRelative,←mul_assoc,source2,next1 3 2 l,source_shift]
  unfold term9
  norm_num [a₀]
  all_goals push_cast
  all_goals (try rw [show (2:ℚ)*((l:ℚ)+1)=2*l+2 by ring])
  all_goals ring

theorem numerator (l:ℕ):solve 3 l*absHead 3 (2*l)=
    rawSpin 0 (2*l)*(term0 (2*l:ℕ)-term1 (2*l:ℕ)-term2 (2*l:ℕ)-term3 (2*l:ℕ)-
      term4 (2*l:ℕ)-term5 (2*l:ℕ)-term6 (2*l:ℕ)-term7 (2*l:ℕ)-term8 (2*l:ℕ)-term9 (2*l:ℕ)):=by
  rw [solve]
  norm_num only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
    show (3:ℕ)+1=4 by decide,show 3-0=3 by decide,show 3-1=2 by decide,
    show 3-2=1 by decide,show (2:ℕ)+1=3 by decide,show (1:ℕ)+1=2 by decide,
    sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  rw [div_mul_cancel₀ _ (head_pos 3 (2*l)).ne',
    MellinOddRRAllOddFourthRawRatio.exact,contribution1,contribution2,contribution3,contribution4,
    contribution5,contribution6,contribution7,contribution8,contribution9]
  unfold term0
  ring

theorem fourth (l:ℕ):solve 3 l=prediction 3 l:=by
  have H:=numerator l
  rw [MellinOddRRAllOddFourthShellBalance.balance (by positivity:0≤((2*l:ℕ):ℚ)),
    raw0_product] at H
  unfold term10 at H
  apply mul_right_cancel₀ (head_pos 3 (2*l)).ne'
  rw [H,MellinOddRRAllOddFourthTreeRatio.actual,MellinOddRRAllOddChargeThreeThirdTree.abs_heads]
  ring

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    (g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l) ∧ g 3 l=prediction 3 l:=by
  exact ⟨MellinOddRRAllOddThirdShellOptical.physical g E l,
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 3 l).trans (fourth l)⟩

#print axioms fourth
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddFourthShellOptical
