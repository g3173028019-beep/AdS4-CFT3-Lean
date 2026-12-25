import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 19. -/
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

theorem raw19 (J:ℚ):term19 J=rawNum19 J/rawDen19 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 3) (wave (J+2*0) 3 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 3) (olderDen (J+2*0) 3)
    (waveNum (J+2*0) 3 0) (waveDen (J+2*0) 3 0)
    (shape_frac J 0) (older_frac (J+2*0) 3 (by decide)) (wave_frac (J+2*0) 3 0 (by decide) (by decide))

theorem reduced19 {J:ℚ} (H:0≤J):term19 J=num19 J/den19 J:=by
  rw [raw19]
  have N:rawNum19 J=num19 J*cancel19 J:=by
    unfold rawNum19 num19 cancel19 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w30Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen19 J=den19 J*cancel19 J:=by
    unfold rawDen19 den19 cancel19 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w30Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel19 J≠0:=by unfold cancel19;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear19 {J:ℚ} (H:0≤J):den J*term19 J=num19 J*factor19 J:=by
  rw [reduced19 H]
  have E:den J=den19 J*factor19 J:=by unfold den den19 factor19;ring
  have P:0<den19 J:=by unfold den19;positivity
  rw [E]
  calc
    _=factor19 J*((num19 J/den19 J)*den19 J):=by ring
    _=num19 J*factor19 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear19
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
