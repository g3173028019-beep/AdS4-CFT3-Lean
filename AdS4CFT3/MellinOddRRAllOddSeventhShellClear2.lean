import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 2. -/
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

theorem raw2 (J:ℚ):term2 J=rawNum2 J/rawDen2 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 0) (wave (J+2*1) 0 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 0) (olderDen (J+2*1) 0)
    (waveNum (J+2*1) 0 1) (waveDen (J+2*1) 0 1)
    (shape_frac J 1) (older_frac (J+2*1) 0 (by decide)) (wave_frac (J+2*1) 0 1 (by decide) (by decide))

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  rw [raw2]
  have N:rawNum2 J=num2 J*cancel2 J:=by
    unfold rawNum2 num2 cancel2 shapeNum olderNum waveNum  w01Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen2 J=den2 J*cancel2 J:=by
    unfold rawDen2 den2 cancel2 shapeDen olderDen waveDen  w01Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel2 J≠0:=by unfold cancel2;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear2 {J:ℚ} (H:0≤J):den J*term2 J=num2 J*factor2 J:=by
  rw [reduced2 H]
  have E:den J=den2 J*factor2 J:=by unfold den den2 factor2;ring
  have P:0<den2 J:=by unfold den2;positivity
  rw [E]
  calc
    _=factor2 J*((num2 J/den2 J)*den2 J):=by ring
    _=num2 J*factor2 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear2
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
