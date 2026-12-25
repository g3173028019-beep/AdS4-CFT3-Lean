import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 5. -/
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

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 4) (older (J+2*4) 0) (wave (J+2*4) 0 4)
    (shapeNum J 4) (shapeDen J 4) (olderNum (J+2*4) 0) (olderDen (J+2*4) 0)
    (waveNum (J+2*4) 0 4) (waveDen (J+2*4) 0 4)
    (shape_frac J 4) (older_frac (J+2*4) 0 (by decide)) (wave_frac (J+2*4) 0 4 (by decide) (by decide))

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by
    unfold rawNum5 num5 cancel5 shapeNum olderNum waveNum  w04Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen5 J=den5 J*cancel5 J:=by
    unfold rawDen5 den5 cancel5 shapeDen olderDen waveDen  w04Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel5 J≠0:=by unfold cancel5;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear5 {J:ℚ} (H:0≤J):den J*term5 J=num5 J*factor5 J:=by
  rw [reduced5 H]
  have E:den J=den5 J*factor5 J:=by unfold den den5 factor5;ring
  have P:0<den5 J:=by unfold den5;positivity
  rw [E]
  calc
    _=factor5 J*((num5 J/den5 J)*den5 J):=by ring
    _=num5 J*factor5 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear5
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
