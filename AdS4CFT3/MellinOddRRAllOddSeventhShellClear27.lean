import AdS4CFT3.MellinOddRRAllOddSeventhShellData
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
/-! Exact original s19 RR optical residual contribution 27. -/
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

theorem raw27 (J:ℚ):term27 J=rawNum27 J/rawDen27 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 5) (wave (J+2*1) 5 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 5) (olderDen (J+2*1) 5)
    (waveNum (J+2*1) 5 1) (waveDen (J+2*1) 5 1)
    (shape_frac J 1) (older_frac (J+2*1) 5 (by decide)) (wave_frac (J+2*1) 5 1 (by decide) (by decide))

theorem reduced27 {J:ℚ} (H:0≤J):term27 J=num27 J/den27 J:=by
  rw [raw27]
  have N:rawNum27 J=num27 J*cancel27 J:=by
    unfold rawNum27 num27 cancel27 shapeNum olderNum waveNum MellinOddRRAllOddSixthShellData.num21 w51Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen27 J=den27 J*cancel27 J:=by
    unfold rawDen27 den27 cancel27 shapeDen olderDen waveDen MellinOddRRAllOddSixthShellData.den21 w51Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel27 J≠0:=by unfold cancel27;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear27 {J:ℚ} (H:0≤J):den J*term27 J=num27 J*factor27 J:=by
  rw [reduced27 H]
  have E:den J=den27 J*factor27 J:=by unfold den den27 factor27;ring
  have P:0<den27 J:=by unfold den27;positivity
  rw [E]
  calc
    _=factor27 J*((num27 J/den27 J)*den27 J):=by ring
    _=num27 J*factor27 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear27
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
