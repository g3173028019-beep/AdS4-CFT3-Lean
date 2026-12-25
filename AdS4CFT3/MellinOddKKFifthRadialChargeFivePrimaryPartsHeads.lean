import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
/-!
# Exact rational components of the actual charge 5, inward 5 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryParts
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

def old0Num (J:ℚ):ℚ:=1
def old0Den (J:ℚ):ℚ:=1
theorem old0Eq (J:ℚ):older J 0=old0Num J/old0Den J:=by
  simp only [older,old0Num,old0Den]
  norm_num

def old1Num (J:ℚ):ℚ:=28*(J + 9/2)*(J^2 + 10*J + 25/2)
def old1Den (J:ℚ):ℚ:=9*(2*J + 3)*(2*J + 10)*(2*J + 17)
theorem old1Eq (J:ℚ):older J 1=old1Num J/old1Den J:=by
  simp only [older,angularDifference,old1Num,old1Den]
  all_goals (congr 1 <;> ring)

def old2Num (J:ℚ):ℚ:=280*(J + 9/2)*(J + 11/2)*(8*J^4 - 1*6*J^3 + 198*J^3 - 1*13*J^2 + 1476*J^2 - 1*12*J + 3744*J + 11513/4)
def old2Den (J:ℚ):ℚ:=396*(2*J + 3)*(2*J + 5)*(2*J + 10)*(2*J + 12)*(2*J + 19)*(2*J + 21)
theorem old2Eq (J:ℚ):older J 2=old2Num J/old2Den J:=by
  simp only [older,simplified,MellinOddKKSecondRadialPrimaryFactor.poly,old2Num,old2Den]
  all_goals (congr 1 <;> ring)

def old3Num (J:ℚ):ℚ:=(J + 9/2)*(J + 11/2)*(J + 13/2)*(26880*J^6 + 1128960*J^5 + 18039840*J^4 + 136321920*J^3 + 497442120*J^2 + 832996080*J + 502963020)
def old3Den (J:ℚ):ℚ:=3432*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 10)*(2*J + 12)*(2*J + 14)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem old3Eq (J:ℚ):older J 3=old3Num J/old3Den J:=by
  simp only [older,closed,MellinOddKKThirdRadialPrimaryFactor.factor,MellinOddKKThirdRadialPrimaryFactor.reducedClosed,MellinOddKKThirdRadialPrimaryFactor.poly,old3Num,old3Den]
  all_goals (rw [←mul_div_assoc] <;> congr 1 <;> ring)

def old4Num (J:ℚ):ℚ:=49*(J + 3)*(J + 4)*(2*J + 13)*(2*J + 15)*(32*J + 176)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)
def old4Den (J:ℚ):ℚ:=2555904*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(11*J + 33)
theorem old4Eq (J:ℚ):older J 4=old4Num J/old4Den J:=by
  simp only [older,MellinOddKKFourthRadialChargeFivePrimaryData.gain,MellinOddKKFourthRadialChargeFivePrimaryData.headRatio,old4Num,old4Den]
  rw [div_mul_div_comm]
  all_goals (congr 1 <;> ring)


#print axioms old3Eq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryParts
