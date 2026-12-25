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

theorem numFactor8 (J:ℚ):rawNum8 J=num8 J*cancel8 J:=by
  unfold rawNum8 num8 cancel8 w03Num S3Num old0Num spin0Num spin1Num spin2Num
  ring

#print axioms numFactor8
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
