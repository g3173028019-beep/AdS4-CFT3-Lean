import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 18. -/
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

theorem raw18 (J:ℚ):term18 J=rawNum18 J/rawDen18 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 4) (older (J+2*4) 2) (wave (J+2*4) 2 4)
    (shapeNum J 4) (shapeDen J 4) (olderNum (J+2*4) 2) (olderDen (J+2*4) 2)
    (waveNum (J+2*4) 2 4) (waveDen (J+2*4) 2 4)
    (shape_frac J 4) (older_frac (J+2*4) 2 (by decide)) (wave_frac (J+2*4) 2 4 (by decide) (by decide))

theorem reduced18 {J:ℚ} (H:0≤J):term18 J=num18 J/den18 J:=by
  rw [raw18]
  have N:rawNum18 J=num18 J*cancel18 J:=by
    unfold rawNum18 num18 cancel18 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w24Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen18 J=den18 J*cancel18 J:=by
    unfold rawDen18 den18 cancel18 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w24Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel18 J≠0:=by unfold cancel18;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear18 {J:ℚ} (H:0≤J):den J*term18 J=num18 J*factor18 J:=by
  rw [reduced18 H]
  have E:den J=den18 J*factor18 J:=by unfold den den18 factor18;ring
  have P:0<den18 J:=by unfold den18;positivity
  rw [E]
  calc
    _=factor18 J*((num18 J/den18 J)*den18 J):=by ring
    _=num18 J*factor18 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear18
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
