import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 22. -/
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

theorem raw22 (J:ℚ):term22 J=rawNum22 J/rawDen22 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 3) (older (J+2*3) 3) (wave (J+2*3) 3 3)
    (shapeNum J 3) (shapeDen J 3) (olderNum (J+2*3) 3) (olderDen (J+2*3) 3)
    (waveNum (J+2*3) 3 3) (waveDen (J+2*3) 3 3)
    (shape_frac J 3) (older_frac (J+2*3) 3 (by decide)) (wave_frac (J+2*3) 3 3 (by decide) (by decide))

theorem reduced22 {J:ℚ} (H:0≤J):term22 J=num22 J/den22 J:=by
  rw [raw22]
  have N:rawNum22 J=num22 J*cancel22 J:=by
    unfold rawNum22 num22 cancel22 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w33Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen22 J=den22 J*cancel22 J:=by
    unfold rawDen22 den22 cancel22 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w33Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel22 J≠0:=by unfold cancel22;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear22 {J:ℚ} (H:0≤J):den J*term22 J=num22 J*factor22 J:=by
  rw [reduced22 H]
  have E:den J=den22 J*factor22 J:=by unfold den den22 factor22;ring
  have P:0<den22 J:=by unfold den22;positivity
  rw [E]
  calc
    _=factor22 J*((num22 J/den22 J)*den22 J):=by ring
    _=num22 J*factor22 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear22
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
