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

def b0Num (J:ℚ):ℚ:=108164081025/16777216
def b0Den (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)
theorem b0Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c0 (7/2)*MellinOddKKSixthRadialClosedSource.poleSix (9) J=b0Num J/b0Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c0 MellinOddKKSixthRadialClosedSource.poleSix b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=383107725/524288
def b1Den (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)
theorem b1Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c1 (7/2)*MellinOddKKFifthRadialClosedSource.poleFive (9) J=b1Num J/b1Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c1 MellinOddKKFifthRadialClosedSource.poleFive b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=12733875/262144
def b2Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
theorem b2Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c2 (7/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J=b2Num J/b2Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c2 MellinOddKKFourthRadialClosedSource.poleFour b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=86625/32768
def b3Den (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)
theorem b3Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c3 (7/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J=b3Num J/b3Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c3 MellinOddKKThirdRadialClosedSource.poleThree b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=4725/32768
def b4Den (J:ℚ):ℚ:=(J + 7)*(J + 8)*(J + 10)*(J + 11)
theorem b4Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c4 (7/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J=b4Num J/b4Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c4 MellinOddKKSecondRadialClosedSource.poleTwo b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b5Num (J:ℚ):ℚ:=21/2048
def b5Den (J:ℚ):ℚ:=(J + 8)*(J + 10)
theorem b5Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c5 (7/2)*MellinOddKKSecondRadialClosedSource.poleOne (9) J=b5Num J/b5Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c5 MellinOddKKSecondRadialClosedSource.poleOne b5Num b5Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b6Num (J:ℚ):ℚ:=21/1024
def b6Den (J:ℚ):ℚ:=9
theorem b6Eq (J:ℚ):MellinOddKKSixthRadialClosedSource.c6 (7/2)/(9)=b6Num J/b6Den J:=by
  unfold MellinOddKKSixthRadialClosedSource.c6 b6Num b6Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=655360*J^12 + 70778880*J^11 + 3391160320*J^10 + 94991155200*J^9 + 1726125383680*J^8 + 21349142691840*J^7 + 183488743055360*J^6 + 1099170315878400*J^5 + 4533264808040960*J^4 + 12489438581729280*J^3 + 21690596922648320*J^2 + 21164431353638400*J + 8686806305688000
def gDen (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(143*J + 286)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gNum gDen
  all_goals (congr 1 <;> ring)

def hNum (J:ℚ):ℚ:=7*(J + 2)*(J + 3)*(2*J + 15)*(2*J + 17)
def hDen (J:ℚ):ℚ:=71303168*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  all_goals (congr 1 <;> ring)

#print axioms gEq
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryParts
