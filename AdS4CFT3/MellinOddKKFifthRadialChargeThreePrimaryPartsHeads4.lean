import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
/-!
# Exact rational components of the actual charge 3, inward 5 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

def old4Num (J:ℚ):ℚ:=3600*(J + 2)*(J + 3)*(2*J + 11)*(2*J + 13)*(256*J^8 + 14336*J^7 + 333056*J^6 + 4153856*J^5 + 30104144*J^4 + 128510144*J^3 + 313180024*J^2 + 395710224*J + 196777305)
def old4Den (J:ℚ):ℚ:=84344832*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem old4Eq (J:ℚ):older J 4=old4Num J/old4Den J:=by
  simp only [older,MellinOddKKFourthRadialChargeThreePrimaryData.gain,MellinOddKKFourthRadialChargeThreePrimaryData.gainPoly,MellinOddKKFourthRadialChargeThreePrimaryData.headRatio,old4Num,old4Den]
  rw [div_mul_div_comm]
  congr 1 <;> ring


#print axioms old4Eq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryParts
