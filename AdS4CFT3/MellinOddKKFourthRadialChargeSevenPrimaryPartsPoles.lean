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

def b0Num (J:ℚ):ℚ:=3031875/65536
def b0Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
theorem b0Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c0 (11/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J=b0Num J/b0Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c0 MellinOddKKFourthRadialClosedSource.poleFour b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=20625/2048
def b1Den (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)
theorem b1Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c1 (11/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J=b1Num J/b1Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c1 MellinOddKKThirdRadialClosedSource.poleThree b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=1575/1024
def b2Den (J:ℚ):ℚ:=(J + 7)*(J + 8)*(J + 10)*(J + 11)
theorem b2Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c2 (11/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J=b2Num J/b2Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c2 MellinOddKKSecondRadialClosedSource.poleTwo b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=35/128
def b3Den (J:ℚ):ℚ:=(J + 8)*(J + 10)
theorem b3Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c3 (11/2)*MellinOddKKSecondRadialClosedSource.poleOne (9) J=b3Num J/b3Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c3 MellinOddKKSecondRadialClosedSource.poleOne b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=175/128
def b4Den (J:ℚ):ℚ:=9
theorem b4Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c4 (11/2)/(9)=b4Num J/b4Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c4 b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc];congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=(2*J + 13)*(1440*J + 7920)*(640*J^8 + 46080*J^7 + 1355136*J^6 + 20922624*J^5 + 182021808*J^4 + 898077888*J^3 + 2444380856*J^2 + 3358586736*J + 1781631513)
def gDen (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(91*J + 364)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gNum gDen
  all_goals (congr 1 <;> ring)

def hNum (J:ℚ):ℚ:=49*(J + 4)*(J + 5)*(2*J + 15)*(2*J + 17)
def hDen (J:ℚ):ℚ:=2785280*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 9)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  all_goals (congr 1 <;> ring)

#print axioms gEq
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryParts
