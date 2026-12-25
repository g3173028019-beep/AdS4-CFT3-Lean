import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 7. -/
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

theorem raw7 (J:ℚ):term7 J=rawNum7 J/rawDen7 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 0) (older (J+2*0) 1) (wave (J+2*0) 1 0)
    (shapeNum J 0) (shapeDen J 0) (olderNum (J+2*0) 1) (olderDen (J+2*0) 1)
    (waveNum (J+2*0) 1 0) (waveDen (J+2*0) 1 0)
    (shape_frac J 0) (older_frac (J+2*0) 1 (by decide)) (wave_frac (J+2*0) 1 0 (by decide) (by decide))

theorem reduced7 {J:ℚ} (H:0≤J):term7 J=num7 J/den7 J:=by
  rw [raw7]
  have N:rawNum7 J=num7 J*cancel7 J:=by
    unfold rawNum7 num7 cancel7 shapeNum olderNum waveNum MellinOddRRAllOddFifthShellData.d1Num w10Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen7 J=den7 J*cancel7 J:=by
    unfold rawDen7 den7 cancel7 shapeDen olderDen waveDen MellinOddRRAllOddFifthShellData.d1Den w10Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel7 J≠0:=by unfold cancel7;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear7 {J:ℚ} (H:0≤J):den J*term7 J=num7 J*factor7 J:=by
  rw [reduced7 H]
  have E:den J=den7 J*factor7 J:=by unfold den den7 factor7;ring
  have P:0<den7 J:=by unfold den7;positivity
  rw [E]
  calc
    _=factor7 J*((num7 J/den7 J)*den7 J):=by ring
    _=num7 J*factor7 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear7
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
