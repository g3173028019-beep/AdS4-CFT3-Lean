import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 12. -/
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

theorem raw12 (J:ℚ):term12 J=rawNum12 J/rawDen12 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 2) (wave (J+2*0) 2 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 2) (olderDen (J+2*0) 2)
    (waveNum (J+2*0) 2 0) (waveDen (J+2*0) 2 0)
    (shape_frac J 0) (older_frac (J+2*0) 2 (by decide)) (wave_frac (J+2*0) 2 0 (by decide) (by decide))

theorem reduced12 {J:ℚ} (H:0≤J):term12 J=num12 J/den12 J:=by
  rw [raw12]
  have N:rawNum12 J=num12 J*cancel12 J:=by
    unfold rawNum12 num12 cancel12 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w20Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen12 J=den12 J*cancel12 J:=by
    unfold rawDen12 den12 cancel12 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w20Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel12 J≠0:=by unfold cancel12;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear12 {J:ℚ} (H:0≤J):den J*term12 J=num12 J*factor12 J:=by
  rw [reduced12 H]
  have E:den J=den12 J*factor12 J:=by unfold den den12 factor12;ring
  have P:0<den12 J:=by unfold den12;positivity
  rw [E]
  calc
    _=factor12 J*((num12 J/den12 J)*den12 J):=by ring
    _=num12 J*factor12 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear12
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
