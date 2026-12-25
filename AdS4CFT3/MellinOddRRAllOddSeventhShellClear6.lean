import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 6. -/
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

theorem raw6 (J:ℚ):term6 J=rawNum6 J/rawDen6 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 5) (older (J+2*5) 0) (wave (J+2*5) 0 5)
    (shapeNum J 5) (shapeDen J 5) (olderNum (J+2*5) 0) (olderDen (J+2*5) 0)
    (waveNum (J+2*5) 0 5) (waveDen (J+2*5) 0 5)
    (shape_frac J 5) (older_frac (J+2*5) 0 (by decide)) (wave_frac (J+2*5) 0 5 (by decide) (by decide))

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  rw [raw6]
  have N:rawNum6 J=num6 J*cancel6 J:=by
    unfold rawNum6 num6 cancel6 shapeNum olderNum waveNum  w05Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen6 J=den6 J*cancel6 J:=by
    unfold rawDen6 den6 cancel6 shapeDen olderDen waveDen  w05Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel6 J≠0:=by unfold cancel6;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear6 {J:ℚ} (H:0≤J):den J*term6 J=num6 J*factor6 J:=by
  rw [reduced6 H]
  have E:den J=den6 J*factor6 J:=by unfold den den6 factor6;ring
  have P:0<den6 J:=by unfold den6;positivity
  rw [E]
  calc
    _=factor6 J*((num6 J/den6 J)*den6 J):=by ring
    _=num6 J*factor6 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear6
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
