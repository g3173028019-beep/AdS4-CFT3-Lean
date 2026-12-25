import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 11. -/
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

theorem raw11 (J:ℚ):term11 J=rawNum11 J/rawDen11 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 3) (older (J+2*3) 1) (wave (J+2*3) 1 3)
    (shapeNum J 3) (shapeDen J 3) (olderNum (J+2*3) 1) (olderDen (J+2*3) 1)
    (waveNum (J+2*3) 1 3) (waveDen (J+2*3) 1 3)
    (shape_frac J 3) (older_frac (J+2*3) 1 (by decide)) (wave_frac (J+2*3) 1 3 (by decide) (by decide))

theorem reduced11 {J:ℚ} (H:0≤J):term11 J=num11 J/den11 J:=by
  rw [raw11]
  have N:rawNum11 J=num11 J*cancel11 J:=by
    unfold rawNum11 num11 cancel11 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w13Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen11 J=den11 J*cancel11 J:=by
    unfold rawDen11 den11 cancel11 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w13Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel11 J≠0:=by unfold cancel11;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear11 {J:ℚ} (H:0≤J):den J*term11 J=num11 J*factor11 J:=by
  rw [reduced11 H]
  have E:den J=den11 J*factor11 J:=by unfold den den11 factor11;ring
  have P:0<den11 J:=by unfold den11;positivity
  rw [E]
  calc
    _=factor11 J*((num11 J/den11 J)*den11 J):=by ring
    _=num11 J*factor11 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear11
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
