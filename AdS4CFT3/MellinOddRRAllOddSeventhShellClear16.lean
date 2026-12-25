import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 16. -/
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

theorem raw16 (J:ℚ):term16 J=rawNum16 J/rawDen16 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 2) (wave (J+2*2) 2 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 2) (olderDen (J+2*2) 2)
    (waveNum (J+2*2) 2 2) (waveDen (J+2*2) 2 2)
    (shape_frac J 2) (older_frac (J+2*2) 2 (by decide)) (wave_frac (J+2*2) 2 2 (by decide) (by decide))

theorem reduced16 {J:ℚ} (H:0≤J):term16 J=num16 J/den16 J:=by
  rw [raw16]
  have N:rawNum16 J=num16 J*cancel16 J:=by
    unfold rawNum16 num16 cancel16 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w22Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen16 J=den16 J*cancel16 J:=by
    unfold rawDen16 den16 cancel16 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w22Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel16 J≠0:=by unfold cancel16;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear16 {J:ℚ} (H:0≤J):den J*term16 J=num16 J*factor16 J:=by
  rw [reduced16 H]
  have E:den J=den16 J*factor16 J:=by unfold den den16 factor16;ring
  have P:0<den16 J:=by unfold den16;positivity
  rw [E]
  calc
    _=factor16 J*((num16 J/den16 J)*den16 J):=by ring
    _=num16 J*factor16 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear16
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
