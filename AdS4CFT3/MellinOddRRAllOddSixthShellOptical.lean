import AdS4CFT3.MellinOddRRAllOddSixthShellBalance
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatio
import AdS4CFT3.MellinOddRRAllOddFifthShellOptical
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
/-!
# Independent sixth consecutive odd pure Einstein-square optical cut

Direct Mellin s17, physical odd τ13. The original u=3 sixteen-mode
RR source is independently projected. The twenty genuine physical
descendants from the preceding five matched shells are subtracted
using the actual new depth-five and depth-four physical Ward waves,
including the independent clipped endpoints. The residual is
compared with the six independently measured tree charges and true
spinning free norms under the same recorded Ward expansion/source
contour assumptions as the five previous shells.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSecondShellOptical (source0 raw0_product)
open MellinOddRRAllOddThirdShellOptical (source1)
open MellinOddRRAllOddFourthShellOptical (source2)
open MellinOddRRAllOddFifthShellOptical (source3 fifth shiftedSource)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddRRAllOddSixthShellData
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
noncomputable section

theorem source4 (l:ℕ):solve 4 l*absHead 4 (2*l)=rawSpin 0 (2*l)*deltaFour (2*l:ℕ):=by
  rw [fifth,MellinOddRRAllOddFifthTreeRatio.actual,MellinOddKKFourthRadialChargeThreePrimaryGain.abs_heads,
    raw0_product,←delta_four (by positivity:0≤((2*l:ℕ):ℚ))]
  ring

theorem olderSource (i l:ℕ) (I:i≤4):
    solve i l*absHead i (2*l)=rawSpin 0 (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact source0 l
  · exact source1 l
  · exact source2 l
  · exact source3 l
  · exact source4 l

theorem trueTransfer (i k l:ℕ) (I:i≤4) (K:k≤5-i):
    absTransfer i (2*(l+k)) (5-i) (2*l)=
      absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  unfold absTransfer absHead
  rw [MellinOddKKFifthRadialChargeThreePrimaryActual.actualTransfer i k l I K]
  ring

theorem contribution (i k l:ℕ) (I:i≤4) (K:k≤5-i):
    solve i (l+k)*absTransfer i (2*(l+k)) (5-i) (2*l)=
      rawSpin 0 (2*l)*ancestor (2*l:ℕ) i k:=by
  rw [trueTransfer i k l I K,←mul_assoc,olderSource i (l+k) I,shiftedSource l k]
  unfold ancestor
  push_cast
  rw [show (2:ℚ)*((l:ℚ)+k)=2*l+2*k by ring]
  ring

theorem numerator (l:ℕ):solve 5 l*absHead 5 (2*l)=
    rawSpin 0 (2*l)*MellinOddRRAllOddSixthShellData.residual (2*l:ℕ):=by
  rw [solve,div_mul_cancel₀ _ (head_pos 5 (2*l)).ne']
  have E:(∑i:Fin 5,∑k∈range (5-i.val+1),solve i.val (l+k)*
      absTransfer i.val (2*(l+k)) (5-i.val) (2*l))=
      rawSpin 0 (2*l)*(∑i∈range 5,∑k∈range (5-i+1),ancestor (2*l:ℕ) i k):=by
    rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑k∈range (5-i+1),ancestor (2*l:ℕ) i k),mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    exact contribution i.val k l (by have:=i.isLt;omega) (by have:=mem_range.mp hk;omega)
  rw [E,MellinOddRRAllOddSixthRawRatio.exact]
  unfold MellinOddRRAllOddSixthShellData.residual
  ring

theorem abs_heads (J:ℕ):absHead 5 J=absHead 0 J*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J:=by
  unfold absHead
  rw [MellinOddKKFifthRadialChargeThreePrimaryGain.heads]
  ring

theorem sixth (l:ℕ):solve 5 l=prediction 5 l:=by
  have H:=numerator l
  rw [MellinOddRRAllOddSixthShellBalance.balance (by positivity:0≤((2*l:ℕ):ℚ)),
    raw0_product] at H
  apply mul_right_cancel₀ (head_pos 5 (2*l)).ne'
  rw [H,MellinOddRRAllOddSixthTreeRatio.actual,abs_heads]
  ring

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ):
    (((g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l) ∧ g 3 l=prediction 3 l) ∧
      g 4 l=prediction 4 l) ∧ g 5 l=prediction 5 l:=by
  exact ⟨MellinOddRRAllOddFifthShellOptical.physical g E l,
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 5 l).trans (sixth l)⟩

#print axioms sixth
#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddSixthShellOptical
