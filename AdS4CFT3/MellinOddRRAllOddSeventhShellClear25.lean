import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 25. -/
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

theorem raw25 (J:ℚ):term25 J=rawNum25 J/rawDen25 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 4) (wave (J+2*2) 4 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 4) (olderDen (J+2*2) 4)
    (waveNum (J+2*2) 4 2) (waveDen (J+2*2) 4 2)
    (shape_frac J 2) (older_frac (J+2*2) 4 (by decide)) (wave_frac (J+2*2) 4 2 (by decide) (by decide))

theorem reduced25 {J:ℚ} (H:0≤J):term25 J=num25 J/den25 J:=by
  rw [raw25]
  have N:rawNum25 J=num25 J*cancel25 J:=by
    unfold rawNum25 num25 cancel25 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.num15 w42Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen25 J=den25 J*cancel25 J:=by
    unfold rawDen25 den25 cancel25 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.den15 w42Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel25 J≠0:=by unfold cancel25;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear25 {J:ℚ} (H:0≤J):den J*term25 J=num25 J*factor25 J:=by
  rw [reduced25 H]
  have E:den J=den25 J*factor25 J:=by unfold den den25 factor25;ring
  have P:0<den25 J:=by unfold den25;positivity
  rw [E]
  calc
    _=factor25 J*((num25 J/den25 J)*den25 J):=by ring
    _=num25 J*factor25 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear25
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
