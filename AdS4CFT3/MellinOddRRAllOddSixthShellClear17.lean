import AdS4CFT3.MellinOddRRAllOddSixthShellClear17Raw
import AdS4CFT3.MellinOddRRAllOddSixthShellClear17Numerator
import AdS4CFT3.MellinOddRRAllOddSixthShellClear17Denominator
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 17. -/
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

theorem reduced17 {J:ℚ} (H:0≤J):term17 J=num17 J/den17 J:=by
  rw [raw17]
  have N:=numFactor17 J
  have D:=denFactor17 J
  have C:cancel17 J≠0:=by unfold cancel17;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear17 {J:ℚ} (H:0≤J):den J*term17 J=num17 J*factor17 J:=by
  rw [reduced17 H]
  have E:den J=den17 J*factor17 J:=by unfold den den17 factor17;ring
  have P:0<den17 J:=by unfold den17;positivity
  rw [E]
  calc
    _=factor17 J*((num17 J/den17 J)*den17 J):=by ring
    _=num17 J*factor17 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear17
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
