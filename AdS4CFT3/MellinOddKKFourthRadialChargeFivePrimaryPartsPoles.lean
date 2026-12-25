import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
/-!
# Exact rational components of the actual charge 5, inward 4 residue

Every term retains its original bare pole or physical ancestor
and the true short radial and spin shift factors. Rational
components are calculated once for the exact denominator clearing.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryParts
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

def b0Num (J:ℚ):ℚ:=1819125/65536
def b0Den (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)
theorem b0Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c0 (9/2)*MellinOddKKFourthRadialClosedSource.poleFour (8) J=b0Num J/b0Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c0 MellinOddKKFourthRadialClosedSource.poleFour b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=23625/4096
def b1Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)
theorem b1Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c1 (9/2)*MellinOddKKThirdRadialClosedSource.poleThree (8) J=b1Num J/b1Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c1 MellinOddKKThirdRadialClosedSource.poleThree b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=1701/2048
def b2Den (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 9)*(J + 10)
theorem b2Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c2 (9/2)*MellinOddKKSecondRadialClosedSource.poleTwo (8) J=b2Num J/b2Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c2 MellinOddKKSecondRadialClosedSource.poleTwo b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=35/256
def b3Den (J:ℚ):ℚ:=(J + 7)*(J + 9)
theorem b3Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c3 (9/2)*MellinOddKKSecondRadialClosedSource.poleOne (8) J=b3Num J/b3Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c3 MellinOddKKSecondRadialClosedSource.poleOne b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=35/64
def b4Den (J:ℚ):ℚ:=8
theorem b4Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c4 (9/2)/(8)=b4Num J/b4Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c4 b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=(32*J + 176)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)
def gDen (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(11*J + 33)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gNum gDen
  all_goals (congr 1 <;> ring)

def hNum (J:ℚ):ℚ:=49*(J + 3)*(J + 4)*(2*J + 13)*(2*J + 15)
def hDen (J:ℚ):ℚ:=2555904*(J + 7)*(J + 8)*(2*J + 5)*(2*J + 7)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  all_goals (congr 1 <;> ring)

#print axioms gEq
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryParts
