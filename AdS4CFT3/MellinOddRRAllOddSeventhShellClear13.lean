import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 13. -/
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

theorem raw13 (J:ℚ):term13 J=rawNum13 J/rawDen13 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 5) (older (J+2*5) 1) (wave (J+2*5) 1 5)
    (shapeNum J 5) (shapeDen J 5) (olderNum (J+2*5) 1) (olderDen (J+2*5) 1)
    (waveNum (J+2*5) 1 5) (waveDen (J+2*5) 1 5)
    (shape_frac J 5) (older_frac (J+2*5) 1 (by decide)) (wave_frac (J+2*5) 1 5 (by decide) (by decide))

theorem reduced13 {J:ℚ} (H:0≤J):term13 J=num13 J/den13 J:=by
  rw [raw13]
  have N:rawNum13 J=num13 J*cancel13 J:=by
    unfold rawNum13 num13 cancel13 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w15Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen13 J=den13 J*cancel13 J:=by
    unfold rawDen13 den13 cancel13 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w15Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel13 J≠0:=by unfold cancel13;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear13 {J:ℚ} (H:0≤J):den J*term13 J=num13 J*factor13 J:=by
  rw [reduced13 H]
  have E:den J=den13 J*factor13 J:=by unfold den den13 factor13;ring
  have P:0<den13 J:=by unfold den13;positivity
  rw [E]
  calc
    _=factor13 J*((num13 J/den13 J)*den13 J):=by ring
    _=num13 J*factor13 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear13
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
