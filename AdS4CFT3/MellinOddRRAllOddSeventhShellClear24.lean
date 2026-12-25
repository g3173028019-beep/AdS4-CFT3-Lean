import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 24. -/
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

theorem raw24 (J:ℚ):term24 J=rawNum24 J/rawDen24 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 4) (wave (J+2*1) 4 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 4) (olderDen (J+2*1) 4)
    (waveNum (J+2*1) 4 1) (waveDen (J+2*1) 4 1)
    (shape_frac J 1) (older_frac (J+2*1) 4 (by decide)) (wave_frac (J+2*1) 4 1 (by decide) (by decide))

theorem reduced24 {J:ℚ} (H:0≤J):term24 J=num24 J/den24 J:=by
  rw [raw24]
  have N:rawNum24 J=num24 J*cancel24 J:=by
    unfold rawNum24 num24 cancel24 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.num15 w41Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen24 J=den24 J*cancel24 J:=by
    unfold rawDen24 den24 cancel24 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.den15 w41Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel24 J≠0:=by unfold cancel24;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear24 {J:ℚ} (H:0≤J):den J*term24 J=num24 J*factor24 J:=by
  rw [reduced24 H]
  have E:den J=den24 J*factor24 J:=by unfold den den24 factor24;ring
  have P:0<den24 J:=by unfold den24;positivity
  rw [E]
  calc
    _=factor24 J*((num24 J/den24 J)*den24 J):=by ring
    _=num24 J*factor24 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear24
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
