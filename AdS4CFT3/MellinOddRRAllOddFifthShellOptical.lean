import AdS4CFT3.MellinOddRRAllOddFifthShellBalance
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatio
import AdS4CFT3.MellinOddRRAllOddFourthShellOptical
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryActual
/-!
# Independent fifth odd pure Einstein-square optical cut, τ15

The original u=2 twelve-mode RR source is independently
projected. The fourteen true physical descendants from the
already matched four earlier shells are subtracted using the
exact fourth-depth p3 Ward transfers, including all physical
clipped endpoints. The residual is compared to the five
independently measured tree charges and true spinning norms.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSecondShellOptical (source0 source_shift raw0_product)
open MellinOddRRAllOddThirdShellOptical (source1)
open MellinOddRRAllOddFourthShellOptical (source2 fourth)
open MellinOddRRAllOddFifthShellData
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
noncomputable section

theorem source3 (l:ℕ):solve 3 l*absHead 3 (2*l)=rawSpin 0 (2*l)*deltaThree (2*l:ℕ):=by
  rw [fourth,MellinOddRRAllOddFourthTreeRatio.actual,MellinOddRRAllOddChargeThreeThirdTree.abs_heads,
    raw0_product,←delta_three (by positivity:0≤((2*l:ℕ):ℚ))]
  ring

theorem olderSource (i l:ℕ) (I:i≤3):
    solve i l*absHead i (2*l)=rawSpin 0 (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact source0 l
  · exact source1 l
  · exact source2 l
  · exact source3 l

theorem shiftedSource (l k:ℕ):
    rawSpin 0 (2*(l+k))=rawSpin 0 (2*l)*shapeProduct (2*l:ℕ) k:=by
  induction k with
  | zero=>simp [shapeProduct]
  | succ k IH=>
    rw [show l+(k+1)=l+k+1 by omega,source_shift (l+k),IH]
    unfold shapeProduct
    rw [prod_range_succ]
    push_cast
    rw [show (2:ℚ)*((l:ℚ)+k)=2*l+2*k by ring]
    ring

theorem trueTransfer (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    absTransfer i (2*(l+k)) (4-i) (2*l)=
      absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  unfold absTransfer absHead
  rw [MellinOddKKFourthRadialChargeThreePrimaryActual.actualTransfer i k l I K]
  ring

theorem contribution (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    solve i (l+k)*absTransfer i (2*(l+k)) (4-i) (2*l)=
      rawSpin 0 (2*l)*ancestor (2*l:ℕ) i k:=by
  rw [trueTransfer i k l I K,←mul_assoc,olderSource i (l+k) I,shiftedSource l k]
  unfold ancestor
  push_cast
  rw [show (2:ℚ)*((l:ℚ)+k)=2*l+2*k by ring]
  ring

theorem numerator (l:ℕ):solve 4 l*absHead 4 (2*l)=rawSpin 0 (2*l)*MellinOddRRAllOddFifthShellData.residual (2*l:ℕ):=by
  rw [solve,div_mul_cancel₀ _ (head_pos 4 (2*l)).ne']
  have E:(∑i:Fin 4,∑k∈range (4-i.val+1),solve i.val (l+k)*
      absTransfer i.val (2*(l+k)) (4-i.val) (2*l))=
      rawSpin 0 (2*l)*(∑i∈range 4,∑k∈range (4-i+1),ancestor (2*l:ℕ) i k):=by
    rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (4-i+1),ancestor (2*l:ℕ) i k),mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    exact contribution i.val k l (by have:=i.isLt;omega) (by have:=mem_range.mp hk;omega)
  rw [E,MellinOddRRAllOddFifthRawRatio.exact]
  unfold MellinOddRRAllOddFifthShellData.residual
  ring

theorem fifth (l:ℕ):solve 4 l=prediction 4 l:=by
  have H:=numerator l
  rw [MellinOddRRAllOddFifthShellBalance.balance (by positivity:0≤((2*l:ℕ):ℚ)),
    raw0_product] at H
  apply mul_right_cancel₀ (head_pos 4 (2*l)).ne'
  rw [H,MellinOddRRAllOddFifthTreeRatio.actual,MellinOddKKFourthRadialChargeThreePrimaryGain.abs_heads]
  ring

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    ((g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l) ∧ g 3 l=prediction 3 l) ∧
      g 4 l=prediction 4 l:=by
  exact ⟨MellinOddRRAllOddFourthShellOptical.physical g E l,
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 4 l).trans (fifth l)⟩

#print axioms fifth
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddFifthShellOptical
