import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 14. -/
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

theorem raw14 (J:ℚ):term14 J=rawNum14 J/rawDen14 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 2) (wave (J+2*2) 2 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 2) (olderDen (J+2*2) 2)
    (waveNum (J+2*2) 2 2) (waveDen (J+2*2) 2 2)
    (shape_frac J 2) (older_frac (J+2*2) 2 (by decide)) (wave_frac (J+2*2) 2 2 (by decide) (by decide))

theorem reduced14 {J:ℚ} (H:0≤J):term14 J=num14 J/den14 J:=by
  rw [raw14]
  have N:rawNum14 J=num14 J*cancel14 J:=by
    unfold rawNum14 num14 cancel14 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w22Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen14 J=den14 J*cancel14 J:=by
    unfold rawDen14 den14 cancel14 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w22Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel14 J≠0:=by unfold cancel14;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear14 {J:ℚ} (H:0≤J):den J*term14 J=num14 J*factor14 J:=by
  rw [reduced14 H]
  have E:den J=den14 J*factor14 J:=by unfold den den14 factor14;ring
  have P:0<den14 J:=by unfold den14;positivity
  rw [E]
  calc
    _=factor14 J*((num14 J/den14 J)*den14 J):=by ring
    _=num14 J*factor14 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear14
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
