import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryData
/-!
# Exact rational components of the original fourth inward p3 residue

The short radial/spin weight products, previously measured
ancestor coefficients, and actual new fourth-depth transfer
functions are preserved as separate numerator/denominator
factors. Only genuine source expressions enter this proof.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed factor reducedClosed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeThreePrimaryData
noncomputable section

def rad0Num (J:ℚ):ℚ:=4*J + 14
def rad0Den (J:ℚ):ℚ:=7*J/2 + 14
theorem rad0Eq (J:ℚ):shiftA (7/2) J=rad0Num J/rad0Den J:=by
  unfold shiftA rad0Num rad0Den
  congr 1 <;> ring

def spin0Num (J:ℚ):ℚ:=(J + 7/2)*(J + 9/2)
def spin0Den (J:ℚ):ℚ:=(J + 5)*(16*J + 64)
theorem spin0Eq (J:ℚ):shiftJ (7/2) (J+0)=spin0Num J/spin0Den J:=by
  unfold shiftJ spin0Num spin0Den
  congr 1 <;> ring

def rad1Num (J:ℚ):ℚ:=5*J + 45/2
def rad1Den (J:ℚ):ℚ:=9*J/2 + 45/2
theorem rad1Eq (J:ℚ):shiftA (9/2) J=rad1Num J/rad1Den J:=by
  unfold shiftA rad1Num rad1Den
  congr 1 <;> ring

def spin1Num (J:ℚ):ℚ:=(J + 11/2)*(J + 13/2)
def spin1Den (J:ℚ):ℚ:=(J + 7)*(16*J + 96)
theorem spin1Eq (J:ℚ):shiftJ (7/2) (J+2)=spin1Num J/spin1Den J:=by
  unfold shiftJ spin1Num spin1Den
  congr 1 <;> ring

def rad2Num (J:ℚ):ℚ:=6*J + 33
def rad2Den (J:ℚ):ℚ:=11*J/2 + 33
theorem rad2Eq (J:ℚ):shiftA (11/2) J=rad2Num J/rad2Den J:=by
  unfold shiftA rad2Num rad2Den
  congr 1 <;> ring

def spin2Num (J:ℚ):ℚ:=(J + 15/2)*(J + 17/2)
def spin2Den (J:ℚ):ℚ:=(J + 9)*(16*J + 128)
theorem spin2Eq (J:ℚ):shiftJ (7/2) (J+4)=spin2Num J/spin2Den J:=by
  unfold shiftJ spin2Num spin2Den
  congr 1 <;> ring

def rad3Num (J:ℚ):ℚ:=7*J + 91/2
def rad3Den (J:ℚ):ℚ:=13*J/2 + 91/2
theorem rad3Eq (J:ℚ):shiftA (13/2) J=rad3Num J/rad3Den J:=by
  unfold shiftA rad3Num rad3Den
  congr 1 <;> ring

def spin3Num (J:ℚ):ℚ:=(J + 19/2)*(J + 21/2)
def spin3Den (J:ℚ):ℚ:=(J + 11)*(16*J + 160)
theorem spin3Eq (J:ℚ):shiftJ (7/2) (J+6)=spin3Num J/spin3Den J:=by
  unfold shiftJ spin3Num spin3Den
  congr 1 <;> ring

def RNum (J:ℚ):ℚ:=rad0Num J*rad1Num J*rad2Num J*rad3Num J
def RDen (J:ℚ):ℚ:=rad0Den J*rad1Den J*rad2Den J*rad3Den J
theorem R_exact (J:ℚ):radialProduct (7/2) J 4=RNum J/RDen J:=by
  unfold radialProduct RNum RDen
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (7/2:ℚ)+0=7/2 by norm_num,show (7/2:ℚ)+1=9/2 by norm_num,
    show (7/2:ℚ)+2=11/2 by norm_num,show (7/2:ℚ)+3=13/2 by norm_num]
  rw [rad0Eq,rad1Eq,rad2Eq,rad3Eq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def S0Num (J:ℚ):ℚ:=1
def S0Den (J:ℚ):ℚ:=1

theorem S0_exact (J:ℚ):spinProduct (7/2) J 0=S0Num J/S0Den J:=by
  unfold spinProduct S0Num S0Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)

def S1Num (J:ℚ):ℚ:=spin0Num J
def S1Den (J:ℚ):ℚ:=spin0Den J

theorem S1_exact (J:ℚ):spinProduct (7/2) J 1=S1Num J/S1Den J:=by
  unfold spinProduct S1Num S1Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num]
  rw [spin0Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)

def S2Num (J:ℚ):ℚ:=spin0Num J*spin1Num J
def S2Den (J:ℚ):ℚ:=spin0Den J*spin1Den J

theorem S2_exact (J:ℚ):spinProduct (7/2) J 2=S2Num J/S2Den J:=by
  unfold spinProduct S2Num S2Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num]
  rw [spin0Eq,spin1Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)

def S3Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J
def S3Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J

theorem S3_exact (J:ℚ):spinProduct (7/2) J 3=S3Num J/S3Den J:=by
  unfold spinProduct S3Num S3Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)

def S4Num (J:ℚ):ℚ:=spin0Num J*spin1Num J*spin2Num J*spin3Num J
def S4Den (J:ℚ):ℚ:=spin0Den J*spin1Den J*spin2Den J*spin3Den J

theorem S4_exact (J:ℚ):spinProduct (7/2) J 4=S4Num J/S4Den J:=by
  unfold spinProduct S4Num S4Den
  norm_num only [prod_range_succ,prod_range_zero,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    show (2:ℚ)*0=0 by norm_num,show (2:ℚ)*1=2 by norm_num,show (2:ℚ)*2=4 by norm_num,show (2:ℚ)*3=6 by norm_num]
  rw [spin0Eq,spin1Eq,spin2Eq,spin3Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev]; ring)

def old0Num (J:ℚ):ℚ:=1
def old0Den (J:ℚ):ℚ:=1
theorem old0Eq (J:ℚ):older J 0=old0Num J/old0Den J:=by
  simp only [older]
  unfold old0Num old0Den
  norm_num

def old1Num (J:ℚ):ℚ:=15*(J + 7/2)*(J^2 + 8*J + 19/2)
def old1Den (J:ℚ):ℚ:=7*(2*J + 3)*(2*J + 8)*(2*J + 13)
theorem old1Eq (J:ℚ):older J 1=old1Num J/old1Den J:=by
  simp only [older]
  unfold angularDifference old1Num old1Den
  all_goals (congr 1 <;> ring)

def old2Num (J:ℚ):ℚ:=120*(J + 7/2)*(J + 9/2)*(6*J^4 - 1*6*J^3 + 126*J^3 - 1*13*J^2 + 798*J^2 - 1*12*J + 1862*J + 5451/4)
def old2Den (J:ℚ):ℚ:=252*(2*J + 3)*(2*J + 5)*(2*J + 8)*(2*J + 10)*(2*J + 15)*(2*J + 17)
theorem old2Eq (J:ℚ):older J 2=old2Num J/old2Den J:=by
  simp only [older]
  unfold simplified MellinOddKKSecondRadialPrimaryFactor.poly old2Num old2Den
  all_goals (congr 1 <;> ring)

def old3Num (J:ℚ):ℚ:=(J + 7/2)*(J + 9/2)*(J + 11/2)*(7200*J^6 + 259200*J^5 + 3600000*J^4 + 24192000*J^3 + 81195300*J^2 + 128314800*J + 74342250)
def old3Den (J:ℚ):ℚ:=2376*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 8)*(2*J + 10)*(2*J + 12)*(2*J + 17)*(2*J + 19)*(2*J + 21)
theorem old3Eq (J:ℚ):older J 3=old3Num J/old3Den J:=by
  simp only [older]
  unfold closed factor reducedClosed MellinOddKKThirdRadialPrimaryFactor.poly old3Num old3Den
  rw [←mul_div_assoc]
  all_goals (congr 1 <;> ring)

def w00Num (J:ℚ):ℚ:=(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)
def w00Den (J:ℚ):ℚ:=25165824*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(2*J + 15)*(2*J + 17)*(2*J + 19)
theorem w00Eq (J:ℚ):wave J 0 0=w00Num J/w00Den J:=by
  simp only [wave]
  unfold MellinOddKKFourthRadialChargeThreeEdgeWaves.W0 w00Num w00Den
  congr 1 <;> ring

def w01Num (J:ℚ):ℚ:=(-J)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J - 1*1)*(2*J + 7)^2*(2*J + 9)^2*(28*J^2 + 224*J + 349)
def w01Den (J:ℚ):ℚ:=688128*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J - 1*1)
theorem w01Eq (J:ℚ):wave J 0 1=w01Num J/w01Den J:=by
  simp only [wave]
  unfold MellinOddKKFourthRadialChargeThreeInteriorWaves.W1 w01Num w01Den
  congr 1 <;> ring

def w02Num (J:ℚ):ℚ:=J*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(112*J^4 + 1344*J^3 + 5576*J^2 + 9264*J + 5063)
def w02Den (J:ℚ):ℚ:=7168*(J + 1)*(J + 2)*(J + 4)*(J + 5)*(2*J + 13)*(2*J + 15)*(2*J - 1*1)*(2*J - 1*3)
theorem w02Eq (J:ℚ):wave J 0 2=w02Num J/w02Den J:=by
  simp only [wave]
  unfold MellinOddKKFourthRadialChargeThreeInteriorWaves.W2 w02Num w02Den
  congr 1 <;> ring

def w03Num (J:ℚ):ℚ:=(5 - J)*(J + 6)*(J + 7)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(28*J^2 + 112*J + 13)
def w03Den (J:ℚ):ℚ:=168*(J + 4)*(2*J + 13)*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)
theorem w03Eq (J:ℚ):wave J 0 3=w03Num J/w03Den J:=by
  simp only [wave]
  unfold MellinOddKKFourthRadialChargeThreeEdgeWaves.W3 w03Num w03Den
  congr 1 <;> ring

def w04Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)*(J - 1*6)*(J - 1*7)
def w04Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)*(2*J - 1*7)
theorem w04Eq (J:ℚ):wave J 0 4=w04Num J/w04Den J:=by
  simp only [wave]
  unfold MellinOddKKFourthRadialChargeThreeEdgeWaves.W4 w04Num w04Den
  congr 1 <;> ring

def w10Num (J:ℚ):ℚ:=(J + 9/2)^2*(J + 11/2)^2*(J + 13/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def w10Den (J:ℚ):ℚ:=48*(2*J + 8)*(2*J + 10)^2*(2*J + 12)^2*(2*J + 14)*(2*J + 17)*(2*J + 19)*(2*J + 21)
theorem w10Eq (J:ℚ):wave J 1 0=w10Num J/w10Den J:=by
  simp only [wave]
  unfold MellinOddKKThirdRadialPrimaryFactor.X3 w10Num w10Den
  congr 1 <;> ring

def w11Num (J:ℚ):ℚ:=-J*(J + 9/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J - 1*1)*(9*J^2 + 81*J + 661/4)
def w11Den (J:ℚ):ℚ:=36*(2*J + 6)*(2*J + 8)*(2*J + 10)*(2*J + 12)*(2*J + 17)*(2*J + 19)*(2*J - 1*1)
theorem w11Eq (J:ℚ):wave J 1 1=w11Num J/w11Den J:=by
  simp only [wave]
  unfold MellinOddKKThirdRadialIntermediateShellForms.wave1 w11Num w11Den
  congr 1 <;> ring

def w12Num (J:ℚ):ℚ:=J*(J + 8)*(J + 9)*(J - 1*1)*(J - 1*2)*(J - 1*3)*(9*J^2 + 63*J + 373/4)
def w12Den (J:ℚ):ℚ:=9*(2*J + 4)*(2*J + 10)*(2*J + 17)*(2*J - 1*1)*(2*J - 1*3)
theorem w12Eq (J:ℚ):wave J 1 2=w12Num J/w12Den J:=by
  simp only [wave]
  unfold MellinOddKKThirdRadialIntermediateShellForms.wave2 w12Num w12Den
  congr 1 <;> ring

def w13Num (J:ℚ):ℚ:=-4*J*(J - 1*1)*(J - 1*2)*(J - 1*3)*(J - 1*4)*(J - 1*5)
def w13Den (J:ℚ):ℚ:=3*(2*J - 1*1)*(2*J - 1*3)*(2*J - 1*5)
theorem w13Eq (J:ℚ):wave J 1 3=w13Num J/w13Den J:=by
  simp only [wave]
  unfold MellinOddKKThirdRadialPrimaryFactor.W3 w13Num w13Den
  congr 1 <;> ring

def w20Num (J:ℚ):ℚ:=(J + 11/2)^2*(J + 13/2)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def w20Den (J:ℚ):ℚ:=8*(2*J + 10)*(2*J + 12)^2*(2*J + 14)*(2*J + 21)*(2*J + 23)
theorem w20Eq (J:ℚ):wave J 2 0=w20Num J/w20Den J:=by
  simp only [wave]
  unfold MellinOddKKSecondRadialHighestWave.highest w20Num w20Den
  congr 1 <;> ring

def w21Num (J:ℚ):ℚ:=-J*(J + 10)*(J + 11)*(J - 1*1)*(22*J^2 + 220*J + 1069/2)
def w21Den (J:ℚ):ℚ:=22*(2*J + 8)*(2*J + 12)*(2*J + 21)*(2*J - 1*1)
theorem w21Eq (J:ℚ):wave J 2 1=w21Num J/w21Den J:=by
  simp only [wave]
  unfold MellinOddKKSecondRadialMiddleWaveForms.middle w21Num w21Den
  congr 1 <;> ring

def w22Num (J:ℚ):ℚ:=2*J*(J - 1*1)*(J - 1*2)*(J - 1*3)
def w22Den (J:ℚ):ℚ:=(2*J - 1*1)*(2*J - 1*3)
theorem w22Eq (J:ℚ):wave J 2 2=w22Num J/w22Den J:=by
  simp only [wave]
  unfold MellinOddKKSecondRadialLowestWaveForms.lowest w22Num w22Den
  congr 1 <;> ring

def w30Num (J:ℚ):ℚ:=(J + 13/2)^2*(J + 12)*(J + 13)
def w30Den (J:ℚ):ℚ:=2*(2*J + 12)*(2*J + 14)*(2*J + 25)
theorem w30Eq (J:ℚ):wave J 3 0=w30Num J/w30Den J:=by
  simp only [wave]
  unfold MellinOddKKFirstRadialPublishedFactor.X w30Num w30Den
  congr 1 <;> ring

def w31Num (J:ℚ):ℚ:=-2*J*(J - 1*1)
def w31Den (J:ℚ):ℚ:=2*J - 1*1
theorem w31Eq (J:ℚ):wave J 3 1=w31Num J/w31Den J:=by
  simp only [wave]
  unfold MellinOddKKFirstRadialPublishedFactor.Y w31Num w31Den
  congr 1 <;> ring

def b0Num (J:ℚ):ℚ:=496125/32768
def b0Den (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 11)
theorem b0Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c0 (7/2)*MellinOddKKFourthRadialClosedSource.poleFour 7 J=b0Num J/b0Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c0 MellinOddKKFourthRadialClosedSource.poleFour b0Num b0Den
  norm_num
  all_goals (rw [←mul_div_assoc]; congr 1 <;> ring)

def b1Num (J:ℚ):ℚ:=6075/2048
def b1Den (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)
theorem b1Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c1 (7/2)*MellinOddKKThirdRadialClosedSource.poleThree 7 J=b1Num J/b1Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c1 MellinOddKKThirdRadialClosedSource.poleThree b1Num b1Den
  norm_num
  all_goals (rw [←mul_div_assoc]; congr 1 <;> ring)

def b2Num (J:ℚ):ℚ:=405/1024
def b2Den (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 8)*(J + 9)
theorem b2Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c2 (7/2)*MellinOddKKSecondRadialClosedSource.poleTwo 7 J=b2Num J/b2Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c2 MellinOddKKSecondRadialClosedSource.poleTwo b2Num b2Den
  norm_num
  all_goals (rw [←mul_div_assoc]; congr 1 <;> ring)

def b3Num (J:ℚ):ℚ:=15/256
def b3Den (J:ℚ):ℚ:=(J + 6)*(J + 8)
theorem b3Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c3 (7/2)*MellinOddKKSecondRadialClosedSource.poleOne 7 J=b3Num J/b3Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c3 MellinOddKKSecondRadialClosedSource.poleOne b3Num b3Den
  norm_num
  all_goals (rw [←mul_div_assoc]; congr 1 <;> ring)

def b4Num (J:ℚ):ℚ:=45/256
def b4Den (J:ℚ):ℚ:=7
theorem b4Eq (J:ℚ):MellinOddKKFourthRadialClosedSource.c4 (7/2)/7=b4Num J/b4Den J:=by
  unfold MellinOddKKFourthRadialClosedSource.c4 b4Num b4Den
  norm_num
  all_goals (rw [←mul_div_assoc]; congr 1 <;> ring)

def gNum (J:ℚ):ℚ:=16*(256*J^8 + 14336*J^7 + 333056*J^6 + 4153856*J^5 + 30104144*J^4 + 128510144*J^3 + 313180024*J^2 + 395710224*J + 196777305)
def gDen (J:ℚ):ℚ:=9*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem gEq (J:ℚ):gain J=gNum J/gDen J:=by
  unfold gain gainPoly gNum gDen
  congr 1 <;> ring

def hNum (J:ℚ):ℚ:=225*(J + 2)*(J + 3)*(2*J + 11)*(2*J + 13)
def hDen (J:ℚ):ℚ:=9371648*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)
theorem hEq (J:ℚ):headRatio J=hNum J/hDen J:=by
  unfold headRatio hNum hDen
  congr 1 <;> ring

end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryParts
