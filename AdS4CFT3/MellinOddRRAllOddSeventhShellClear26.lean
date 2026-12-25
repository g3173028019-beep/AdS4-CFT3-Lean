import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 26. -/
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

theorem raw26 (J:ℚ):term26 J=rawNum26 J/rawDen26 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 5) (wave (J+2*0) 5 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 5) (olderDen (J+2*0) 5)
    (waveNum (J+2*0) 5 0) (waveDen (J+2*0) 5 0)
    (shape_frac J 0) (older_frac (J+2*0) 5 (by decide)) (wave_frac (J+2*0) 5 0 (by decide) (by decide))

theorem reduced26 {J:ℚ} (H:0≤J):term26 J=num26 J/den26 J:=by
  rw [raw26]
  have N:rawNum26 J=num26 J*cancel26 J:=by
    unfold rawNum26 num26 cancel26 shapeNum olderNum waveNum MellinOddRRAllOddSixthShellData.num21 w50Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen26 J=den26 J*cancel26 J:=by
    unfold rawDen26 den26 cancel26 shapeDen olderDen waveDen MellinOddRRAllOddSixthShellData.den21 w50Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel26 J≠0:=by unfold cancel26;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear26 {J:ℚ} (H:0≤J):den J*term26 J=num26 J*factor26 J:=by
  rw [reduced26 H]
  have E:den J=den26 J*factor26 J:=by unfold den den26 factor26;ring
  have P:0<den26 J:=by unfold den26;positivity
  rw [E]
  calc
    _=factor26 J*((num26 J/den26 J)*den26 J):=by ring
    _=num26 J*factor26 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear26
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
