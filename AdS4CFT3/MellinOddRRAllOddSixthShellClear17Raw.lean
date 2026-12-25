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

theorem raw17 (J:ℚ):term17 J=rawNum17 J/rawDen17 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (shapeProduct J 1) (older (J+2*1) 3) (wave (J+2*1) 3 1)
    (shapeNum J 1) (shapeDen J 1) (olderNum (J+2*1) 3) (olderDen (J+2*1) 3)
    (waveNum (J+2*1) 3 1) (waveDen (J+2*1) 3 1)
    (shape_frac J 1) (older_frac (J+2*1) 3 (by decide)) (wave_frac (J+2*1) 3 1 (by decide) (by decide))

#print axioms raw17
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
