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

theorem raw18 (J:ℚ):term18 J=rawNum18 J/rawDen18 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 2) (older (J+2*2) 3) (wave (J+2*2) 3 2)
    (shapeNum J 2) (shapeDen J 2) (olderNum (J+2*2) 3) (olderDen (J+2*2) 3)
    (waveNum (J+2*2) 3 2) (waveDen (J+2*2) 3 2)
    (shape_frac J 2) (older_frac (J+2*2) 3 (by decide)) (wave_frac (J+2*2) 3 2 (by decide) (by decide))

#print axioms raw18
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
