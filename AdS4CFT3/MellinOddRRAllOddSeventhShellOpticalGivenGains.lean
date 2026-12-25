import AdS4CFT3.MellinOddRRAllOddSeventhShellBalance
import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioGivenGains
import AdS4CFT3.MellinOddRRAllOddSixthShellOptical
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActualTransfer
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryHeadScale
import AdS4CFT3.MellinOddRRAllOddUniversalOpticalAssembly
/-!
# Physical seventh odd optical cut with identified two remaining gain equations

Direct Mellin s19, physical odd τ15. The original u=4 twenty-mode
RR source, twenty-seven genuine previously matched Ward descendants,
and seven separately calculated physical tree charges are joined by
the depth-independent absolute optical recurrence. The explicit
physical expansion/contour conditions remain those of the earlier
six matched shells, not an extrapolation of their finite data.
Conditional only on the two explicit actual p3q6 and p5q5 tree gains.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhShellOptical
open Finset
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddTreeCut (prediction)
open MellinOddRRAllOddSecondShellOptical (source0 raw0_product)
open MellinOddRRAllOddThirdShellOptical (source1)
open MellinOddRRAllOddFourthShellOptical (source2)
open MellinOddRRAllOddFifthShellOptical (source3)
open MellinOddRRAllOddSixthShellOptical (source4 sixth)
open MellinOddRRAllOddSeventhShellData
open MellinOddKKSixthRadialChargeThreePrimaryData (wave)
open MellinOddKKChargeReadout (spectrum)
noncomputable section

theorem source5 (l:ℕ):solve 5 l*absHead 5 (2*l)=rawSpin 0 (2*l)*deltaFive (2*l:ℕ):=by
  rw [sixth,MellinOddRRAllOddSixthTreeRatio.actual,MellinOddRRAllOddSixthShellOptical.abs_heads,
    raw0_product,←delta_five (by positivity:0≤((2*l:ℕ):ℚ))]
  ring

theorem olderSource (i l:ℕ) (I:i≤5):
    solve i l*absHead i (2*l)=rawSpin 0 (2*l)*older (2*l:ℕ) i:=by
  interval_cases i
  · rw [older,mul_one];exact source0 l
  · exact source1 l
  · exact source2 l
  · exact source3 l
  · exact source4 l
  · exact source5 l

theorem trueTransfer (i k l:ℕ) (I:i≤5) (K:k≤6-i):
    absTransfer i (2*(l+k)) (6-i) (2*l)=absHead i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  exact MellinOddRRAllOddUniversalOpticalAssembly.abs_transfer i (2*(l+k)) (6-i) (2*l) _
    (MellinOddKKSixthRadialChargeThreePrimaryActual.actualTransfer i k l I K)

theorem abs_heads (J:ℕ):absHead 6 J=absHead 0 J*MellinOddKKSixthRadialChargeThreePrimaryData.headRatio J:=by
  unfold absHead
  rw [MellinOddKKSixthRadialChargeThreePrimaryGain.heads]
  ring

theorem seventh_given (l:ℕ)
    (G3:spectrum 3 6 l=spectrum 3 0 l*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ))
    (G5:spectrum 5 5 l=spectrum 5 0 l*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)):solve 6 l=prediction 6 l:=by
  apply MellinOddRRAllOddUniversalOpticalAssembly.optical 6 l
    MellinOddRRAllOddSeventhRawRatio.ratio older wave
    (MellinOddKKSixthRadialChargeThreePrimaryData.headRatio (2*l:ℕ))
    (MellinOddRRAllOddSeventhTreeRatioData.ratio (2*l:ℕ))
  · exact MellinOddRRAllOddSeventhRawRatio.exact l
  · intro i I k K
    exact olderSource i (l+k) (by have:=mem_range.mp I;omega)
  · intro i I k K
    exact trueTransfer i k l (by have:=mem_range.mp I;omega) (by have:=mem_range.mp K;omega)
  · exact MellinOddRRAllOddSeventhShellBalance.balance (by positivity:0≤((2*l:ℕ):ℚ))
  · exact abs_heads (2*l)
  · exact MellinOddRRAllOddSeventhTreeRatio.actual_given l G3 G5

theorem physical_given (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (l:ℕ)
    (G3:spectrum 3 6 l=spectrum 3 0 l*MellinOddKKSixthRadialChargeThreePrimaryData.gain (2*l:ℕ))
    (G5:spectrum 5 5 l=spectrum 5 0 l*MellinOddKKFifthRadialChargeFivePrimaryData.gain (2*l:ℕ)):
    ((((g 0 l=prediction 0 l ∧ g 1 l=prediction 1 l ∧ g 2 l=prediction 2 l) ∧ g 3 l=prediction 3 l) ∧
      g 4 l=prediction 4 l) ∧ g 5 l=prediction 5 l) ∧ g 6 l=prediction 6 l:=by
  exact ⟨MellinOddRRAllOddSixthShellOptical.physical g E l,
    (MellinOddRRAllOddPrimaryRecurrence.inferred g E 6 l).trans (seventh_given l G3 G5)⟩

#print axioms seventh_given
#print axioms physical_given
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellOptical
