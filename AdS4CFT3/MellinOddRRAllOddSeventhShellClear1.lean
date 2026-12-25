import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 1. -/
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

theorem raw1 (J:ℚ):term1 J=rawNum1 J/rawDen1 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 0) (wave (J+2*0) 0 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 0) (olderDen (J+2*0) 0)
    (waveNum (J+2*0) 0 0) (waveDen (J+2*0) 0 0)
    (shape_frac J 0) (older_frac (J+2*0) 0 (by decide)) (wave_frac (J+2*0) 0 0 (by decide) (by decide))

theorem reduced1 {J:ℚ} (H:0≤J):term1 J=num1 J/den1 J:=by
  rw [raw1]
  have N:rawNum1 J=num1 J*cancel1 J:=by
    unfold rawNum1 num1 cancel1 shapeNum olderNum waveNum  w00Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen1 J=den1 J*cancel1 J:=by
    unfold rawDen1 den1 cancel1 shapeDen olderDen waveDen  w00Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel1 J≠0:=by unfold cancel1;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear1 {J:ℚ} (H:0≤J):den J*term1 J=num1 J*factor1 J:=by
  rw [reduced1 H]
  have E:den J=den1 J*factor1 J:=by unfold den den1 factor1;ring
  have P:0<den1 J:=by unfold den1;positivity
  rw [E]
  calc
    _=factor1 J*((num1 J/den1 J)*den1 J):=by ring
    _=num1 J*factor1 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear1
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
