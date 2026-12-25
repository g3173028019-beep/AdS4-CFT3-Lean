import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 21. -/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
open MellinOddKKFifthRadialChargeThreePrimaryParts
noncomputable section

theorem raw21 (J:ℚ):term21 J=rawNum21 J/rawDen21 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J) (MellinOddRRAllOddSixthTreeRatioData.ratio J)
    (headNum J) (headDen J) (treeNum J) (treeDen J) (head_frac J) (tree_frac J)

theorem reduced21 {J:ℚ} (H:0≤J):term21 J=num21 J/den21 J:=by
  rw [raw21]
  have N:rawNum21 J=num21 J*cancel21 J:=by
    unfold rawNum21 num21 cancel21 headNum treeNum
    norm_num [prod_range_succ] <;> ring
  have D:rawDen21 J=den21 J*cancel21 J:=by
    unfold rawDen21 den21 cancel21 headDen treeDen
    norm_num [prod_range_succ] <;> ring
  have C:cancel21 J≠0:=by unfold cancel21;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear21 {J:ℚ} (H:0≤J):den J*term21 J=num21 J*factor21 J:=by
  rw [reduced21 H]
  have E:den J=den21 J*factor21 J:=by unfold den den21 factor21;ring
  have P:0<den21 J:=by unfold den21;positivity
  rw [E]
  calc
    _=factor21 J*((num21 J/den21 J)*den21 J):=by ring
    _=num21 J*factor21 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear21
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
