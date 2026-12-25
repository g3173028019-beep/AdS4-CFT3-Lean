import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddRRAllOddSixthShellData
/-! Exact original s17 RR optical residual contribution 18. -/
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

theorem denFactor18 (J:ℚ):rawDen18 J=den18 J*cancel18 J:=by
  unfold rawDen18 den18 cancel18 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w32Den
  norm_num [prod_range_succ] <;> ring

#print axioms denFactor18
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
