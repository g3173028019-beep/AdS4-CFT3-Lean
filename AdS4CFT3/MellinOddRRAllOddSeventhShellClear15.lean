import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 15. -/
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

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 2) (wave (J+2*1) 2 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 2) (olderDen (J+2*1) 2)
    (waveNum (J+2*1) 2 1) (waveDen (J+2*1) 2 1)
    (shape_frac J 1) (older_frac (J+2*1) 2 (by decide)) (wave_frac (J+2*1) 2 1 (by decide) (by decide))

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:rawNum15 J=num15 J*cancel15 J:=by
    unfold rawNum15 num15 cancel15 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w21Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen15 J=den15 J*cancel15 J:=by
    unfold rawDen15 den15 cancel15 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w21Den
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
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
