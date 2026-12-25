import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 17. -/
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

theorem raw17 (J:ℚ):term17 J=rawNum17 J/rawDen17 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 3) (older (J+2*3) 2) (wave (J+2*3) 2 3)
    (shapeNum J 3) (shapeDen J 3) (olderNum (J+2*3) 2) (olderDen (J+2*3) 2)
    (waveNum (J+2*3) 2 3) (waveDen (J+2*3) 2 3)
    (shape_frac J 3) (older_frac (J+2*3) 2 (by decide)) (wave_frac (J+2*3) 2 3 (by decide) (by decide))

theorem reduced17 {J:ℚ} (H:0≤J):term17 J=num17 J/den17 J:=by
  rw [raw17]
  have N:rawNum17 J=num17 J*cancel17 J:=by
    unfold rawNum17 num17 cancel17 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w23Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen17 J=den17 J*cancel17 J:=by
    unfold rawDen17 den17 cancel17 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w23Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel17 J≠0:=by unfold cancel17;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear17 {J:ℚ} (H:0≤J):den J*term17 J=num17 J*factor17 J:=by
  rw [reduced17 H]
  have E:den J=den17 J*factor17 J:=by unfold den den17 factor17;ring
  have P:0<den17 J:=by unfold den17;positivity
  rw [E]
  calc
    _=factor17 J*((num17 J/den17 J)*den17 J):=by ring
    _=num17 J*factor17 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear17
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
