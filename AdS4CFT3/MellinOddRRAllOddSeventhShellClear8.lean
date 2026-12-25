import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 8. -/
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

theorem raw8 (J:ℚ):term8 J=rawNum8 J/rawDen8 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 1) (wave (J+2*0) 1 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 1) (olderDen (J+2*0) 1)
    (waveNum (J+2*0) 1 0) (waveDen (J+2*0) 1 0)
    (shape_frac J 0) (older_frac (J+2*0) 1 (by decide)) (wave_frac (J+2*0) 1 0 (by decide) (by decide))

theorem reduced8 {J:ℚ} (H:0≤J):term8 J=num8 J/den8 J:=by
  rw [raw8]
  have N:rawNum8 J=num8 J*cancel8 J:=by
    unfold rawNum8 num8 cancel8 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w10Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen8 J=den8 J*cancel8 J:=by
    unfold rawDen8 den8 cancel8 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w10Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel8 J≠0:=by unfold cancel8;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear8 {J:ℚ} (H:0≤J):den J*term8 J=num8 J*factor8 J:=by
  rw [reduced8 H]
  have E:den J=den8 J*factor8 J:=by unfold den den8 factor8;ring
  have P:0<den8 J:=by unfold den8;positivity
  rw [E]
  calc
    _=factor8 J*((num8 J/den8 J)*den8 J):=by ring
    _=num8 J*factor8 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear8
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
