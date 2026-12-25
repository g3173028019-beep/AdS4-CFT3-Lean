import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 16. -/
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

theorem raw16 (J:ℚ):term16 J=rawNum16 J/rawDen16 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 3) (wave (J+2*0) 3 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 3) (olderDen (J+2*0) 3)
    (waveNum (J+2*0) 3 0) (waveDen (J+2*0) 3 0)
    (shape_frac J 0) (older_frac (J+2*0) 3 (by decide)) (wave_frac (J+2*0) 3 0 (by decide) (by decide))

theorem reduced16 {J:ℚ} (H:0≤J):term16 J=num16 J/den16 J:=by
  rw [raw16]
  have N:rawNum16 J=num16 J*cancel16 J:=by
    unfold rawNum16 num16 cancel16 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w30Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen16 J=den16 J*cancel16 J:=by
    unfold rawDen16 den16 cancel16 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w30Den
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
end AdS4CFT3.MellinOddRRAllOddSixthShellData
