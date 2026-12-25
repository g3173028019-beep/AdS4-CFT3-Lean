import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 8. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
open MellinOddKKFourthRadialChargeFivePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeFivePrimaryData
noncomputable section

theorem raw8 (J:ℚ):term8 J=rawNum8 J/rawDen8 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 3) (older (J+2*3) 0) (wave (J+2*3) 0 3)
    (S3Num J) (S3Den J) (old0Num (J+2*3)) (old0Den (J+2*3))
    (w03Num (J+2*3)) (w03Den (J+2*3)) (S3_exact J) (old0Eq (J+2*3)) (w03Eq (J+2*3))

#print axioms raw8
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
