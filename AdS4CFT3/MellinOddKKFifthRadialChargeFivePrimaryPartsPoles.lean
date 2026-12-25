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

def b0Num (J:ℚ):ℚ:=127702575/262144
def b0Den (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)
theorem b0Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c0 (9/2)*MellinOddKKFifthRadialClosedSource.poleFive (9) J=b0Num J/b0Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c0 MellinOddKKFifthRadialClosedSource.poleFive b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=606375/8192
def b1Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
theorem b1Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c1 (9/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J=b1Num J/b1Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c1 MellinOddKKFourthRadialClosedSource.poleFour b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=28875/4096
def b2Den (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)
theorem b2Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c2 (9/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J=b2Num J/b2Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c2 MellinOddKKThirdRadialClosedSource.poleThree b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=315/512
def b3Den (J:ℚ):ℚ:=(J + 7)*(J + 8)*(J + 10)*(J + 11)
theorem b3Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c3 (9/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J=b3Num J/b3Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c3 MellinOddKKSecondRadialClosedSource.poleTwo b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=35/512
def b4Den (J:ℚ):ℚ:=(J + 8)*(J + 10)
theorem b4Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c4 (9/2)*MellinOddKKSecondRadialClosedSource.poleOne (9) J=b4Num J/b4Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c4 MellinOddKKSecondRadialClosedSource.poleOne b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b5Num (J:ℚ):ℚ:=7/32
def b5Den (J:ℚ):ℚ:=9
theorem b5Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c5 (9/2)/(9)=b5Num J/b5Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c5 b5Num b5Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=(384*J + 2496)*(512*J^10 + 46080*J^9 + 1782400*J^8 + 38753280*J^7 + 520443840*J^6 + 4474382976*J^5 + 24749927824*J^4 + 86455738944*J^3 + 181609862822*J^2 + 206014023468*J + 95081327775)
def gDen (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(13*J + 39)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gNum gDen
  all_goals (congr 1 <;> ring)

def hNum (J:ℚ):ℚ:=49*(J + 3)*(J + 4)*(2*J + 15)*(2*J + 17)
def hDen (J:ℚ):ℚ:=40108032*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 7)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  all_goals (congr 1 <;> ring)

#print axioms gEq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryParts
