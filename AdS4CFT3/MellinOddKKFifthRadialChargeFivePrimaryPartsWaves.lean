import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryPartsWaves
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
attribute [local irreducible] MellinOddKKFourthRadialChargeSevenPrimaryData.wave

def w00Num (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)
def w00Den (J:ℚ):ℚ:=4026531840*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem w00Eq (J:ℚ):wave J 0 0=w00Num J/w00Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveEdgeK0.W,w00Num,w00Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w01Num (J:ℚ):ℚ:=(-J)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J - 1*1)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(36*J^2 + 396*J + 881)
def w01Den (J:ℚ):ℚ:=(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J - 1*1)*(113246208*J + 339738624)
theorem w01Eq (J:ℚ):wave J 0 1=w01Num J/w01Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveInteriorWaves.W1,w01Num,w01Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w02Num (J:ℚ):ℚ:=J*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(2*J + 9)^2*(528*J^4 + 9504*J^3 + 60104*J^2 + 156024*J + 139981)
def w02Den (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J - 1*1)*(2*J - 1*3)*(3244032*J + 6488064)
theorem w02Eq (J:ℚ):wave J 0 2=w02Num J/w02Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveInteriorWaves.W2,w02Num,w02Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w03Num (J:ℚ):ℚ:=(-J)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(528*J^4 + 7392*J^3 + 34760*J^2 + 62216*J + 35085)
def w03Den (J:ℚ):ℚ:=(J + 2)*(J + 5)*(J + 6)*(2*J + 17)*(2*J + 19)*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(50688*J + 50688)
theorem w03Eq (J:ℚ):wave J 0 3=w03Num J/w03Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveEdgeK3.W,w03Num,w03Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w04Num (J:ℚ):ℚ:=(J + 8)*(J + 9)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(J - 1*6)*(J - 1*7)*(36*J^2 + 180*J + 17)
def w04Den (J:ℚ):ℚ:=(2*J + 17)*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(2*J - 1*7)*(432*J + 2160)
theorem w04Eq (J:ℚ):wave J 0 4=w04Num J/w04Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveEdgeK4.W,w04Num,w04Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w05Num (J:ℚ):ℚ:=-4*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(J - 1*6)*(J - 1*7)*(J - 1*8)*(J - 1*9)
def w05Den (J:ℚ):ℚ:=15*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(2*J - 1*7)*(2*J - 1*9)
theorem w05Eq (J:ℚ):wave J 0 5=w05Num J/w05Den J:=by
  simp only [wave,MellinOddKKFifthRadialChargeFiveAllWaves.W,MellinOddKKFifthRadialChargeFiveEdgeK5.W,w05Num,w05Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w10Num (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2
def w10Den (J:ℚ):ℚ:=25165824*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
theorem w10Eq (J:ℚ):wave J 1 0=w10Num J/w10Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w00Eq J

def w11Num (J:ℚ):ℚ:=(-J)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J - 1*1)*(2*J + 11)^2*(2*J + 13)^2*(44*J^2 + 528*J + 1425)
def w11Den (J:ℚ):ℚ:=(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J - 1*1)*(1081344*J + 4325376)
theorem w11Eq (J:ℚ):wave J 1 1=w11Num J/w11Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w01Eq J

def w12Num (J:ℚ):ℚ:=J*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(2288*J^4 + 45760*J^3 + 333320*J^2 + 1045200*J + 1188207)
def w12Den (J:ℚ):ℚ:=(J + 4)*(J + 6)*(J + 7)*(2*J + 21)*(2*J + 23)*(2*J - 1*1)*(2*J - 1*3)*(146432*J + 439296)
theorem w12Eq (J:ℚ):wave J 1 2=w12Num J/w12Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w02Eq J

def w13Num (J:ℚ):ℚ:=(-J)*(J + 10)*(J + 11)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(44*J^2 + 352*J + 545)
def w13Den (J:ℚ):ℚ:=(J + 6)*(2*J + 21)*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(264*J + 528)
theorem w13Eq (J:ℚ):wave J 1 3=w13Num J/w13Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w03Eq J

def w14Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(J - 1*6)*(J - 1*7)
def w14Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(2*J - 1*7)
theorem w14Eq (J:ℚ):wave J 1 4=w14Num J/w14Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w04Eq J

def w20Num (J:ℚ):ℚ:=(J + 13/2)^2*(J + 15/2)^2*(J + 17/2)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)
def w20Den (J:ℚ):ℚ:=48*(2*J + 12)*(2*J + 14)^2*(2*J + 16)^2*(2*J + 18)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem w20Eq (J:ℚ):wave J 2 0=w20Num J/w20Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w10Eq J

def w21Num (J:ℚ):ℚ:=-J*(J + 13/2)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J - 1*1)*(13*J^2 + 169*J + 2097/4)
def w21Den (J:ℚ):ℚ:=52*(2*J + 10)*(2*J + 12)*(2*J + 14)*(2*J + 16)*(2*J + 25)*(2*J + 27)*(2*J - 1*1)
theorem w21Eq (J:ℚ):wave J 2 1=w21Num J/w21Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w11Eq J

def w22Num (J:ℚ):ℚ:=J*(J + 12)*(J + 13)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(13*J^2 + 143*J + 1473/4)
def w22Den (J:ℚ):ℚ:=13*(2*J + 8)*(2*J + 14)*(2*J + 25)*(2*J - 1*1)*(2*J - 1*3)
theorem w22Eq (J:ℚ):wave J 2 2=w22Num J/w22Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w12Eq J

def w23Num (J:ℚ):ℚ:=-4*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)
def w23Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)
theorem w23Eq (J:ℚ):wave J 2 3=w23Num J/w23Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w13Eq J

def w30Num (J:ℚ):ℚ:=(J + 15/2)^2*(J + 17/2)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)
def w30Den (J:ℚ):ℚ:=8*(2*J + 14)*(2*J + 16)^2*(2*J + 18)*(2*J + 29)*(2*J + 31)
theorem w30Eq (J:ℚ):wave J 3 0=w30Num J/w30Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w20Eq J

def w31Num (J:ℚ):ℚ:=-J*(J + 14)*(J + 15)*(J - 1*1)*(30*J^2 + 420*J + 2897/2)
def w31Den (J:ℚ):ℚ:=30*(2*J + 12)*(2*J + 16)*(2*J + 29)*(2*J - 1*1)
theorem w31Eq (J:ℚ):wave J 3 1=w31Num J/w31Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w21Eq J

def w32Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)
def w32Den (J:ℚ):ℚ:=(2*J - 1*1)*(2*J - 1*3)
theorem w32Eq (J:ℚ):wave J 3 2=w32Num J/w32Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w22Eq J

def w40Num (J:ℚ):ℚ:=(J + 17/2)^2*(J + 16)*(J + 17)
def w40Den (J:ℚ):ℚ:=2*(2*J + 16)*(2*J + 18)*(2*J + 33)
theorem w40Eq (J:ℚ):wave J 4 0=w40Num J/w40Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w30Eq J

def w41Num (J:ℚ):ℚ:=-2*J*(J - 1*1)
def w41Den (J:ℚ):ℚ:=2*J - 1*1
theorem w41Eq (J:ℚ):wave J 4 1=w41Num J/w41Den J:=by
  exact MellinOddKKFourthRadialChargeSevenPrimaryParts.w31Eq J

#print axioms w00Eq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryParts
