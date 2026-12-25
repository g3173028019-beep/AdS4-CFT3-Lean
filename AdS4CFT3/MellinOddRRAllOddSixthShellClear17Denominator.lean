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

theorem denFactor17 (J:ℚ):rawDen17 J=den17 J*cancel17 J:=by
  unfold rawDen17 den17 cancel17 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w31Den
  norm_num [prod_range_succ] <;> ring

#print axioms denFactor17
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
