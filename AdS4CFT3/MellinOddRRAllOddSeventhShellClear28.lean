import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 28. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhShellData
open MellinOddKKSixthRadialChargeThreePrimaryParts
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKSixthRadialChargeThreePrimaryData (wave)
open MellinOddKKSixthRadialChargeThreePrimaryParts
noncomputable section

theorem raw28 (J:ℚ):term28 J=rawNum28 J/rawDen28 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two (MellinOddKKSixthRadialChargeThreePrimaryData.headRatio J) (MellinOddRRAllOddSeventhTreeRatioData.ratio J)
    (headNum J) (headDen J) (treeNum J) (treeDen J) (head_frac J) (tree_frac J)

theorem reduced28 {J:ℚ} (H:0≤J):term28 J=num28 J/den28 J:=by
  rw [raw28]
  have N:rawNum28 J=num28 J*cancel28 J:=by
    unfold rawNum28 num28 cancel28 headNum treeNum
    norm_num [prod_range_succ] <;> ring
  have D:rawDen28 J=den28 J*cancel28 J:=by
    unfold rawDen28 den28 cancel28 headDen treeDen
    norm_num [prod_range_succ] <;> ring
  have C:cancel28 J≠0:=by unfold cancel28;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear28 {J:ℚ} (H:0≤J):den J*term28 J=num28 J*factor28 J:=by
  rw [reduced28 H]
  have E:den J=den28 J*factor28 J:=by unfold den den28 factor28;ring
  have P:0<den28 J:=by unfold den28;positivity
  rw [E]
  calc
    _=factor28 J*((num28 J/den28 J)*den28 J):=by ring
    _=num28 J*factor28 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear28
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
