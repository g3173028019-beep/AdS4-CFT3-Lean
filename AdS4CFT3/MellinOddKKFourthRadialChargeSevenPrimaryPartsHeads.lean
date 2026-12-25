import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
/-!
# Exact rational components of the actual charge 7, inward 4 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

def old0Num (J:ℚ):ℚ:=1
def old0Den (J:ℚ):ℚ:=1
theorem old0Eq (J:ℚ):older J 0=old0Num J/old0Den J:=by
  simp only [older,old0Num,old0Den]
  norm_num

def old1Num (J:ℚ):ℚ:=45*(J + 11/2)*(J^2 + 12*J + 31/2)
def old1Den (J:ℚ):ℚ:=11*(2*J + 3)*(2*J + 12)*(2*J + 21)
theorem old1Eq (J:ℚ):older J 1=old1Num J/old1Den J:=by
  simp only [older,angularDifference,old1Num,old1Den]
  all_goals (congr 1 <;> ring)

def old2Num (J:ℚ):ℚ:=540*(J + 11/2)*(J + 13/2)*(10*J^4 - 1*6*J^3 + 286*J^3 - 1*13*J^2 + 2442*J^2 - 1*12*J + 6578*J + 20895/4)
def old2Den (J:ℚ):ℚ:=572*(2*J + 3)*(2*J + 5)*(2*J + 12)*(2*J + 14)*(2*J + 23)*(2*J + 25)
theorem old2Eq (J:ℚ):older J 2=old2Num J/old2Den J:=by
  simp only [older,simplified,MellinOddKKSecondRadialPrimaryFactor.poly,old2Num,old2Den]
  all_goals (congr 1 <;> ring)

def old3Num (J:ℚ):ℚ:=(J + 11/2)*(J + 13/2)*(J + 15/2)*(75600*J^6 + 3628800*J^5 + 65484720*J^4 + 547223040*J^3 + 2133611550*J^2 + 3729408480*J + 2318250375)
def old3Den (J:ℚ):ℚ:=4680*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 12)*(2*J + 14)*(2*J + 16)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem old3Eq (J:ℚ):older J 3=old3Num J/old3Den J:=by
  simp only [older,closed,MellinOddKKThirdRadialPrimaryFactor.factor,MellinOddKKThirdRadialPrimaryFactor.reducedClosed,MellinOddKKThirdRadialPrimaryFactor.poly,old3Num,old3Den]
  all_goals (rw [←mul_div_assoc] <;> congr 1 <;> ring)


#print axioms old3Eq
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryParts
