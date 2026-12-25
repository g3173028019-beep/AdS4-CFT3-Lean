import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 23. -/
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

theorem raw23 (J:ℚ):term23 J=rawNum23 J/rawDen23 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 4) (wave (J+2*0) 4 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 4) (olderDen (J+2*0) 4)
    (waveNum (J+2*0) 4 0) (waveDen (J+2*0) 4 0)
    (shape_frac J 0) (older_frac (J+2*0) 4 (by decide)) (wave_frac (J+2*0) 4 0 (by decide) (by decide))

theorem reduced23 {J:ℚ} (H:0≤J):term23 J=num23 J/den23 J:=by
  rw [raw23]
  have N:rawNum23 J=num23 J*cancel23 J:=by
    unfold rawNum23 num23 cancel23 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.num15 w40Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen23 J=den23 J*cancel23 J:=by
    unfold rawDen23 den23 cancel23 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.den15 w40Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel23 J≠0:=by unfold cancel23;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear23 {J:ℚ} (H:0≤J):den J*term23 J=num23 J*factor23 J:=by
  rw [reduced23 H]
  have E:den J=den23 J*factor23 J:=by unfold den den23 factor23;ring
  have P:0<den23 J:=by unfold den23;positivity
  rw [E]
  calc
    _=factor23 J*((num23 J/den23 J)*den23 J):=by ring
    _=num23 J*factor23 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear23
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
