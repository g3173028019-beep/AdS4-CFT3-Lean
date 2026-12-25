import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 4. -/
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

theorem raw4 (J:ℚ):term4 J=rawNum4 J/rawDen4 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 3) (older (J+2*3) 0) (wave (J+2*3) 0 3)
    (shapeNum J 3) (shapeDen J 3) (olderNum (J+2*3) 0) (olderDen (J+2*3) 0)
    (waveNum (J+2*3) 0 3) (waveDen (J+2*3) 0 3)
    (shape_frac J 3) (older_frac (J+2*3) 0 (by decide)) (wave_frac (J+2*3) 0 3 (by decide) (by decide))

theorem reduced4 {J:ℚ} (H:0≤J):term4 J=num4 J/den4 J:=by
  rw [raw4]
  have N:rawNum4 J=num4 J*cancel4 J:=by
    unfold rawNum4 num4 cancel4 shapeNum olderNum waveNum  w03Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen4 J=den4 J*cancel4 J:=by
    unfold rawDen4 den4 cancel4 shapeDen olderDen waveDen  w03Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel4 J≠0:=by unfold cancel4;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear4 {J:ℚ} (H:0≤J):den J*term4 J=num4 J*factor4 J:=by
  rw [reduced4 H]
  have E:den J=den4 J*factor4 J:=by unfold den den4 factor4;ring
  have P:0<den4 J:=by unfold den4;positivity
  rw [E]
  calc
    _=factor4 J*((num4 J/den4 J)*den4 J):=by ring
    _=num4 J*factor4 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear4
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
