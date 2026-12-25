import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 15. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
open MellinOddKKFifthRadialChargeFivePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  unfold term15 ancestor rawNum15 rawDen15
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 3) (older (J+2*3) 1) (wave (J+2*3) 1 3)
    (S3Num J) (S3Den J) (old1Num (J+2*3)) (old1Den (J+2*3))
    (w13Num (J+2*3)) (w13Den (J+2*3)) (S3_exact J) (old1Eq (J+2*3)) (w13Eq (J+2*3))

#print axioms raw15
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
