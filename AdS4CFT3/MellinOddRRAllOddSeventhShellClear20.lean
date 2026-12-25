import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 20. -/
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

theorem raw20 (J:ℚ):term20 J=rawNum20 J/rawDen20 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 3) (wave (J+2*1) 3 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 3) (olderDen (J+2*1) 3)
    (waveNum (J+2*1) 3 1) (waveDen (J+2*1) 3 1)
    (shape_frac J 1) (older_frac (J+2*1) 3 (by decide)) (wave_frac (J+2*1) 3 1 (by decide) (by decide))

theorem reduced20 {J:ℚ} (H:0≤J):term20 J=num20 J/den20 J:=by
  rw [raw20]
  have N:rawNum20 J=num20 J*cancel20 J:=by
    unfold rawNum20 num20 cancel20 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w31Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen20 J=den20 J*cancel20 J:=by
    unfold rawDen20 den20 cancel20 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w31Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel20 J≠0:=by unfold cancel20;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear20 {J:ℚ} (H:0≤J):den J*term20 J=num20 J*factor20 J:=by
  rw [reduced20 H]
  have E:den J=den20 J*factor20 J:=by unfold den den20 factor20;ring
  have P:0<den20 J:=by unfold den20;positivity
  rw [E]
  calc
    _=factor20 J*((num20 J/den20 J)*den20 J):=by ring
    _=num20 J*factor20 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear20
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
