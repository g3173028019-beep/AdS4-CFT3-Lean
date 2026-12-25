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

theorem denFactor8 (J:ℚ):rawDen8 J=den8 J*cancel8 J:=by
  unfold rawDen8 den8 cancel8 old0Den w03Den S3Den spin0Den spin1Den spin2Den
  ring

#print axioms denFactor8
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
