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

def w00Num (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2
def w00Den (J:ℚ):ℚ:=25165824*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
theorem w00Eq (J:ℚ):wave J 0 0=w00Num J/w00Den J:=by
  simp only [wave,MellinOddKKFourthRadialChargeSevenAllWaves.W,MellinOddKKFourthRadialChargeSevenEdgeK0.W,w00Num,w00Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w01Num (J:ℚ):ℚ:=(-J)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J - 1*1)*(2*J + 11)^2*(2*J + 13)^2*(44*J^2 + 528*J + 1425)
def w01Den (J:ℚ):ℚ:=(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J - 1*1)*(1081344*J + 4325376)
theorem w01Eq (J:ℚ):wave J 0 1=w01Num J/w01Den J:=by
  simp only [wave,MellinOddKKFourthRadialChargeSevenAllWaves.W,MellinOddKKFourthRadialChargeSevenInteriorWaves.W1,w01Num,w01Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w02Num (J:ℚ):ℚ:=J*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(2288*J^4 + 45760*J^3 + 333320*J^2 + 1045200*J + 1188207)
def w02Den (J:ℚ):ℚ:=(J + 4)*(J + 6)*(J + 7)*(2*J + 21)*(2*J + 23)*(2*J - 1*1)*(2*J - 1*3)*(146432*J + 439296)
theorem w02Eq (J:ℚ):wave J 0 2=w02Num J/w02Den J:=by
  simp only [wave,MellinOddKKFourthRadialChargeSevenAllWaves.W,MellinOddKKFourthRadialChargeSevenEdgeK2.W,w02Num,w02Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w03Num (J:ℚ):ℚ:=(-J)*(J + 10)*(J + 11)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(44*J^2 + 352*J + 545)
def w03Den (J:ℚ):ℚ:=(J + 6)*(2*J + 21)*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(264*J + 528)
theorem w03Eq (J:ℚ):wave J 0 3=w03Num J/w03Den J:=by
  simp only [wave,MellinOddKKFourthRadialChargeSevenAllWaves.W,MellinOddKKFourthRadialChargeSevenEdgeK3.W,w03Num,w03Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w04Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(J - 1*6)*(J - 1*7)
def w04Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(2*J - 1*7)
theorem w04Eq (J:ℚ):wave J 0 4=w04Num J/w04Den J:=by
  simp only [wave,MellinOddKKFourthRadialChargeSevenAllWaves.W,MellinOddKKFourthRadialChargeSevenEdgeK4.W,w04Num,w04Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w10Num (J:ℚ):ℚ:=(J + 13/2)^2*(J + 15/2)^2*(J + 17/2)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)
def w10Den (J:ℚ):ℚ:=48*(2*J + 12)*(2*J + 14)^2*(2*J + 16)^2*(2*J + 18)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem w10Eq (J:ℚ):wave J 1 0=w10Num J/w10Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKThirdRadialPrimaryFactor.X3,w10Num,w10Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w11Num (J:ℚ):ℚ:=-J*(J + 13/2)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J - 1*1)*(13*J^2 + 169*J + 2097/4)
def w11Den (J:ℚ):ℚ:=52*(2*J + 10)*(2*J + 12)*(2*J + 14)*(2*J + 16)*(2*J + 25)*(2*J + 27)*(2*J - 1*1)
theorem w11Eq (J:ℚ):wave J 1 1=w11Num J/w11Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKThirdRadialIntermediateShellForms.wave1,w11Num,w11Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w12Num (J:ℚ):ℚ:=J*(J + 12)*(J + 13)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(13*J^2 + 143*J + 1473/4)
def w12Den (J:ℚ):ℚ:=13*(2*J + 8)*(2*J + 14)*(2*J + 25)*(2*J - 1*1)*(2*J - 1*3)
theorem w12Eq (J:ℚ):wave J 1 2=w12Num J/w12Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKThirdRadialIntermediateShellForms.wave2,w12Num,w12Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w13Num (J:ℚ):ℚ:=-4*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)
def w13Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)
theorem w13Eq (J:ℚ):wave J 1 3=w13Num J/w13Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKThirdRadialPrimaryFactor.W3,w13Num,w13Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w20Num (J:ℚ):ℚ:=(J + 15/2)^2*(J + 17/2)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)
def w20Den (J:ℚ):ℚ:=8*(2*J + 14)*(2*J + 16)^2*(2*J + 18)*(2*J + 29)*(2*J + 31)
theorem w20Eq (J:ℚ):wave J 2 0=w20Num J/w20Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKSecondRadialHighestWave.highest,w20Num,w20Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w21Num (J:ℚ):ℚ:=-J*(J + 14)*(J + 15)*(J - 1*1)*(30*J^2 + 420*J + 2897/2)
def w21Den (J:ℚ):ℚ:=30*(2*J + 12)*(2*J + 16)*(2*J + 29)*(2*J - 1*1)
theorem w21Eq (J:ℚ):wave J 2 1=w21Num J/w21Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKSecondRadialMiddleWaveForms.middle,w21Num,w21Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w22Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)
def w22Den (J:ℚ):ℚ:=(2*J - 1*1)*(2*J - 1*3)
theorem w22Eq (J:ℚ):wave J 2 2=w22Num J/w22Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKSecondRadialLowestWaveForms.lowest,w22Num,w22Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w30Num (J:ℚ):ℚ:=(J + 17/2)^2*(J + 16)*(J + 17)
def w30Den (J:ℚ):ℚ:=2*(2*J + 16)*(2*J + 18)*(2*J + 33)
theorem w30Eq (J:ℚ):wave J 3 0=w30Num J/w30Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKFirstRadialPublishedFactor.X,w30Num,w30Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)

def w31Num (J:ℚ):ℚ:=-2*J*(J - 1*1)
def w31Den (J:ℚ):ℚ:=2*J - 1*1
theorem w31Eq (J:ℚ):wave J 3 1=w31Num J/w31Den J:=by
  simp only [wave,MellinOddKKLowDepthPhysicalWaveTable.W,MellinOddKKFirstRadialPublishedFactor.Y,w31Num,w31Den]
  all_goals (norm_num only [Nat.cast_ofNat])
  all_goals (congr 1 <;> ring)


#print axioms w00Eq
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryParts
