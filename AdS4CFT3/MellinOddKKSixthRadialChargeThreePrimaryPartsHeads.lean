import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-!
# Exact rational components of the actual charge 3, inward 6 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

def old0Num (J:ℚ):ℚ:=1
def old0Den (J:ℚ):ℚ:=1
theorem old0Eq (J:ℚ):older J 0=old0Num J/old0Den J:=by
  simp only [older,old0Num,old0Den]
  norm_num

def old1Num (J:ℚ):ℚ:=15*(J + 7/2)*(J^2 + 8*J + 19/2)
def old1Den (J:ℚ):ℚ:=7*(2*J + 3)*(2*J + 8)*(2*J + 13)
theorem old1Eq (J:ℚ):older J 1=old1Num J/old1Den J:=by
  simp only [older,angularDifference,old1Num,old1Den]
  all_goals (congr 1 <;> ring)

def old2Num (J:ℚ):ℚ:=120*(J + 7/2)*(J + 9/2)*(6*J^4 - 1*6*J^3 + 126*J^3 - 1*13*J^2 + 798*J^2 - 1*12*J + 1862*J + 5451/4)
def old2Den (J:ℚ):ℚ:=252*(2*J + 3)*(2*J + 5)*(2*J + 8)*(2*J + 10)*(2*J + 15)*(2*J + 17)
theorem old2Eq (J:ℚ):older J 2=old2Num J/old2Den J:=by
  simp only [older,simplified,MellinOddKKSecondRadialPrimaryFactor.poly,old2Num,old2Den]
  all_goals (congr 1 <;> ring)

def old3Num (J:ℚ):ℚ:=(J + 7/2)*(J + 9/2)*(J + 11/2)*(7200*J^6 + 259200*J^5 + 3600000*J^4 + 24192000*J^3 + 81195300*J^2 + 128314800*J + 74342250)
def old3Den (J:ℚ):ℚ:=2376*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 8)*(2*J + 10)*(2*J + 12)*(2*J + 17)*(2*J + 19)*(2*J + 21)
theorem old3Eq (J:ℚ):older J 3=old3Num J/old3Den J:=by
  simp only [older,closed,MellinOddKKThirdRadialPrimaryFactor.factor,MellinOddKKThirdRadialPrimaryFactor.reducedClosed,MellinOddKKThirdRadialPrimaryFactor.poly,old3Num,old3Den]
  all_goals (rw [←mul_div_assoc] <;> congr 1 <;> ring)

def old4Num (J:ℚ):ℚ:=3600*(J + 2)*(J + 3)*(2*J + 11)*(2*J + 13)*(256*J^8 + 14336*J^7 + 333056*J^6 + 4153856*J^5 + 30104144*J^4 + 128510144*J^3 + 313180024*J^2 + 395710224*J + 196777305)
def old4Den (J:ℚ):ℚ:=84344832*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem old4Eq (J:ℚ):older J 4=old4Num J/old4Den J:=by
  simp only [older,MellinOddKKFourthRadialChargeThreePrimaryData.gain,MellinOddKKFourthRadialChargeThreePrimaryData.gainPoly,MellinOddKKFourthRadialChargeThreePrimaryData.headRatio,old4Num,old4Den]
  rw [div_mul_div_comm]
  all_goals (congr 1 <;> ring)

def old5Num (J:ℚ):ℚ:=21*(J + 2)*(J + 3)*(2*J + 13)*(2*J + 15)*(49152*J^10 + 3932160*J^9 + 135946240*J^8 + 2660761600*J^7 + 32456682496*J^6 + 256210124800*J^5 + 1317084175360*J^4 + 4327262617600*J^3 + 8642294607552*J^2 + 9405787991040*J + 4194742960800)
def old5Den (J:ℚ):ℚ:=13631488*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(33*J + 66)
theorem old5Eq (J:ℚ):older J 5=old5Num J/old5Den J:=by
  simp only [older,MellinOddKKFifthRadialChargeThreePrimaryData.gain,MellinOddKKFifthRadialChargeThreePrimaryData.headRatio,old5Num,old5Den]
  rw [div_mul_div_comm]
  all_goals (congr 1 <;> ring)


#print axioms old3Eq
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryParts
