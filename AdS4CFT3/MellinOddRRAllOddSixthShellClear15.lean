import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 15. -/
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

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 3) (older (J+2*3) 2) (wave (J+2*3) 2 3)
    (shapeNum J 3) (shapeDen J 3) (olderNum (J+2*3) 2) (olderDen (J+2*3) 2)
    (waveNum (J+2*3) 2 3) (waveDen (J+2*3) 2 3)
    (shape_frac J 3) (older_frac (J+2*3) 2 (by decide)) (wave_frac (J+2*3) 2 3 (by decide) (by decide))

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:rawNum15 J=num15 J*cancel15 J:=by
    unfold rawNum15 num15 cancel15 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w23Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen15 J=den15 J*cancel15 J:=by
    unfold rawDen15 den15 cancel15 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w23Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel15 J≠0:=by unfold cancel15;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear15 {J:ℚ} (H:0≤J):den J*term15 J=num15 J*factor15 J:=by
  rw [reduced15 H]
  have E:den J=den15 J*factor15 J:=by unfold den den15 factor15;ring
  have P:0<den15 J:=by unfold den15;positivity
  rw [E]
  calc
    _=factor15 J*((num15 J/den15 J)*den15 J):=by ring
    _=num15 J*factor15 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear15
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
