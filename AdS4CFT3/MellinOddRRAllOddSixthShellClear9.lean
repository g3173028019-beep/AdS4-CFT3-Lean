import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 9. -/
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

theorem raw9 (J:ℚ):term9 J=rawNum9 J/rawDen9 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 1) (wave (J+2*2) 1 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 1) (olderDen (J+2*2) 1)
    (waveNum (J+2*2) 1 2) (waveDen (J+2*2) 1 2)
    (shape_frac J 2) (older_frac (J+2*2) 1 (by decide)) (wave_frac (J+2*2) 1 2 (by decide) (by decide))

theorem reduced9 {J:ℚ} (H:0≤J):term9 J=num9 J/den9 J:=by
  rw [raw9]
  have N:rawNum9 J=num9 J*cancel9 J:=by
    unfold rawNum9 num9 cancel9 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w12Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen9 J=den9 J*cancel9 J:=by
    unfold rawDen9 den9 cancel9 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w12Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel9 J≠0:=by unfold cancel9;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear9 {J:ℚ} (H:0≤J):den J*term9 J=num9 J*factor9 J:=by
  rw [reduced9 H]
  have E:den J=den9 J*factor9 J:=by unfold den den9 factor9;ring
  have P:0<den9 J:=by unfold den9;positivity
  rw [E]
  calc
    _=factor9 J*((num9 J/den9 J)*den9 J):=by ring
    _=num9 J*factor9 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear9
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
