import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 10. -/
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

theorem raw10 (J:ℚ):term10 J=rawNum10 J/rawDen10 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 1) (wave (J+2*2) 1 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 1) (olderDen (J+2*2) 1)
    (waveNum (J+2*2) 1 2) (waveDen (J+2*2) 1 2)
    (shape_frac J 2) (older_frac (J+2*2) 1 (by decide)) (wave_frac (J+2*2) 1 2 (by decide) (by decide))

theorem reduced10 {J:ℚ} (H:0≤J):term10 J=num10 J/den10 J:=by
  rw [raw10]
  have N:rawNum10 J=num10 J*cancel10 J:=by
    unfold rawNum10 num10 cancel10 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w12Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen10 J=den10 J*cancel10 J:=by
    unfold rawDen10 den10 cancel10 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w12Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel10 J≠0:=by unfold cancel10;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear10 {J:ℚ} (H:0≤J):den J*term10 J=num10 J*factor10 J:=by
  rw [reduced10 H]
  have E:den J=den10 J*factor10 J:=by unfold den den10 factor10;ring
  have P:0<den10 J:=by unfold den10;positivity
  rw [E]
  calc
    _=factor10 J*((num10 J/den10 J)*den10 J):=by ring
    _=num10 J*factor10 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear10
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
