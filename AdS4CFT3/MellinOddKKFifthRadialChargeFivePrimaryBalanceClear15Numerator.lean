import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Polynomial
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

theorem numFactor15 (J:ℚ):rawNum15 J=num15 J*cancel15 J:=by
  unfold rawNum15 num15 cancel15 old1Num w13Num S3Num spin0Num spin1Num spin2Num
  exact MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Polynomial.polynomial15 J

#print axioms numFactor15
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
