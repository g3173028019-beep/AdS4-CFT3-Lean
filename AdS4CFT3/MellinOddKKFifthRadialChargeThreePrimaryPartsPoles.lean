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

def b0Num (J:ℚ):ℚ:=265228425/1048576
def b0Den (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
theorem b0Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c0 (7/2)*MellinOddKKFifthRadialClosedSource.poleFive (8) J=b0Num J/b0Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c0 MellinOddKKFifthRadialClosedSource.poleFive b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=38201625/1048576
def b1Den (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)
theorem b1Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c1 (7/2)*MellinOddKKFourthRadialClosedSource.poleFour (8) J=b1Num J/b1Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c1 MellinOddKKFourthRadialClosedSource.poleFour b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=212625/65536
def b2Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)
theorem b2Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c2 (7/2)*MellinOddKKThirdRadialClosedSource.poleThree (8) J=b2Num J/b2Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c2 MellinOddKKThirdRadialClosedSource.poleThree b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=8505/32768
def b3Den (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 9)*(J + 10)
theorem b3Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c3 (7/2)*MellinOddKKSecondRadialClosedSource.poleTwo (8) J=b3Num J/b3Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c3 MellinOddKKSecondRadialClosedSource.poleTwo b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=105/4096
def b4Den (J:ℚ):ℚ:=(J + 7)*(J + 9)
theorem b4Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c4 (7/2)*MellinOddKKSecondRadialClosedSource.poleOne (8) J=b4Num J/b4Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c4 MellinOddKKSecondRadialClosedSource.poleOne b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b5Num (J:ℚ):ℚ:=63/1024
def b5Den (J:ℚ):ℚ:=8
theorem b5Eq (J:ℚ):MellinOddKKFifthRadialClosedSource.c5 (7/2)/(8)=b5Num J/b5Den J:=by
  unfold MellinOddKKFifthRadialClosedSource.c5 b5Num b5Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=49152*J^10 + 3932160*J^9 + 135946240*J^8 + 2660761600*J^7 + 32456682496*J^6 + 256210124800*J^5 + 1317084175360*J^4 + 4327262617600*J^3 + 8642294607552*J^2 + 9405787991040*J + 4194742960800
def gDen (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(33*J + 66)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gNum gDen
  all_goals (congr 1 <;> ring)

def hNum (J:ℚ):ℚ:=21*(J + 2)*(J + 3)*(2*J + 13)*(2*J + 15)
def hDen (J:ℚ):ℚ:=13631488*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  all_goals (congr 1 <;> ring)

#print axioms gEq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryParts
