import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryParts
/-! Exact common positive polynomial denominator of the actual physical residue. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
open MellinOddKKFifthRadialChargeFivePrimaryParts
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

def den (J:ℚ):ℚ:=88096490127360*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c0 (9/2)*MellinOddKKFifthRadialClosedSource.poleFive (9) J)
def rawNum0 (J:ℚ):ℚ:=RNum J*b0Num J
def rawDen0 (J:ℚ):ℚ:=RDen J*b0Den J
def num0 (J:ℚ):ℚ:=6251175*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den0 (J:ℚ):ℚ:=278528*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)
def factor0 (J:ℚ):ℚ:=316293120*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel0 (J:ℚ):ℚ:=19305/524288

def term1 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c1 (9/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J)
def rawNum1 (J:ℚ):ℚ:=RNum J*b1Num J
def rawDen1 (J:ℚ):ℚ:=RDen J*b1Den J
def num1 (J:ℚ):ℚ:=385875*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den1 (J:ℚ):ℚ:=113152*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def factor1 (J:ℚ):ℚ:=778567680*(J + 4)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel1 (J:ℚ):ℚ:=1485/16384

def term2 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c2 (9/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J)
def rawNum2 (J:ℚ):ℚ:=RNum J*b2Num J
def rawDen2 (J:ℚ):ℚ:=RDen J*b2Den J
def num2 (J:ℚ):ℚ:=18375*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den2 (J:ℚ):ℚ:=56576*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)
def factor2 (J:ℚ):ℚ:=1557135360*(J + 4)*(J + 5)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel2 (J:ℚ):ℚ:=1485/8192

def term3 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c3 (9/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J)
def rawNum3 (J:ℚ):ℚ:=RNum J*b3Num J
def rawDen3 (J:ℚ):ℚ:=RDen J*b3Den J
def num3 (J:ℚ):ℚ:=2205*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den3 (J:ℚ):ℚ:=77792*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)
def factor3 (J:ℚ):ℚ:=1132462080*(J + 4)*(J + 5)*(J + 6)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel3 (J:ℚ):ℚ:=135/1024

def term4 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c4 (9/2)*MellinOddKKSecondRadialClosedSource.poleOne (9) J)
def rawNum4 (J:ℚ):ℚ:=RNum J*b4Num J
def rawDen4 (J:ℚ):ℚ:=RDen J*b4Den J
def num4 (J:ℚ):ℚ:=245*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den4 (J:ℚ):ℚ:=77792*(J + 5)*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)
def factor4 (J:ℚ):ℚ:=1132462080*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel4 (J:ℚ):ℚ:=135/1024

def term5 (J:ℚ):ℚ:=radialProduct (9/2) J 5*(MellinOddKKFifthRadialClosedSource.c5 (9/2)/(9))
def rawNum5 (J:ℚ):ℚ:=RNum J*b5Num J
def rawDen5 (J:ℚ):ℚ:=RDen J*b5Den J
def num5 (J:ℚ):ℚ:=49*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den5 (J:ℚ):ℚ:=43758*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)
def factor5 (J:ℚ):ℚ:=2013265920*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel5 (J:ℚ):ℚ:=135/64

def term6 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum6 (J:ℚ):ℚ:=S0Num J*old0Num (J+2*0)*w00Num (J+2*0)
def rawDen6 (J:ℚ):ℚ:=S0Den J*old0Den (J+2*0)*w00Den (J+2*0)
def num6 (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)
def den6 (J:ℚ):ℚ:=4026531840*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor6 (J:ℚ):ℚ:=21879*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel6 (J:ℚ):ℚ:=1

def term7 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum7 (J:ℚ):ℚ:=S1Num J*old0Num (J+2*1)*w01Num (J+2*1)
def rawDen7 (J:ℚ):ℚ:=S1Den J*old0Den (J+2*1)*w01Den (J+2*1)
def num7 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2*(36*J^2 + 540*J + 1817)
def den7 (J:ℚ):ℚ:=7247757312*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def factor7 (J:ℚ):ℚ:=12155*(J + 4)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel7 (J:ℚ):ℚ:=1/4

def term8 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum8 (J:ℚ):ℚ:=S2Num J*old0Num (J+2*2)*w02Num (J+2*2)
def rawDen8 (J:ℚ):ℚ:=S2Den J*old0Den (J+2*2)*w02Den (J+2*2)
def num8 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(528*J^4 + 17952*J^3 + 224840*J^2 + 1228216*J + 2469165)
def den8 (J:ℚ):ℚ:=13287555072*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor8 (J:ℚ):ℚ:=6630*(J + 4)*(J + 5)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 31)*(2*J + 33)
def cancel8 (J:ℚ):ℚ:=1/16

def term9 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum9 (J:ℚ):ℚ:=S3Num J*old0Num (J+2*3)*w03Num (J+2*3)
def rawDen9 (J:ℚ):ℚ:=S3Den J*old0Den (J+2*3)*w03Den (J+2*3)
def num9 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(528*J^4 + 20064*J^3 + 281864*J^2 + 1733864*J + 3940701)
def den9 (J:ℚ):ℚ:=13287555072*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 29)*(2*J + 31)
def factor9 (J:ℚ):ℚ:=6630*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 33)
def cancel9 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)/64

def term10 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum10 (J:ℚ):ℚ:=S4Num J*old0Num (J+2*4)*w04Num (J+2*4)
def rawDen10 (J:ℚ):ℚ:=S4Den J*old0Den (J+2*4)*w04Den (J+2*4)
def num10 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 16)*(J + 17)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(36*J^2 + 756*J + 3761)
def den10 (J:ℚ):ℚ:=7247757312*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 33)
def factor10 (J:ℚ):ℚ:=12155*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)
def cancel10 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/256

def term11 (J:ℚ):ℚ:=ancestor J 0 5
def rawNum11 (J:ℚ):ℚ:=S5Num J*old0Num (J+2*5)*w05Num (J+2*5)
def rawDen11 (J:ℚ):ℚ:=S5Den J*old0Den (J+2*5)*w05Den (J+2*5)
def num11 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def den11 (J:ℚ):ℚ:=4026531840*(J + 11)*(J + 12)*(J + 13)*(J + 14)
def factor11 (J:ℚ):ℚ:=21879*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel11 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)/256

def term12 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum12 (J:ℚ):ℚ:=S0Num J*old1Num (J+2*0)*w10Num (J+2*0)
def rawDen12 (J:ℚ):ℚ:=S0Den J*old1Den (J+2*0)*w10Den (J+2*0)
def num12 (J:ℚ):ℚ:=7*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)*(2*J^2 + 20*J + 25)
def den12 (J:ℚ):ℚ:=452984832*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def factor12 (J:ℚ):ℚ:=194480*(J + 4)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel12 (J:ℚ):ℚ:=2*J + 17

def term13 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum13 (J:ℚ):ℚ:=S1Num J*old1Num (J+2*1)*w11Num (J+2*1)
def rawDen13 (J:ℚ):ℚ:=S1Den J*old1Den (J+2*1)*w11Den (J+2*1)
def num13 (J:ℚ):ℚ:=-7*(J + 1)*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(2*J^2 + 28*J + 73)*(44*J^2 + 704*J + 2657)
def den13 (J:ℚ):ℚ:=1245708288*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor13 (J:ℚ):ℚ:=70720*(J + 4)*(J + 5)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 19)*(2*J + 23)*(2*J + 31)*(2*J + 33)
def cancel13 (J:ℚ):ℚ:=1/4

def term14 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum14 (J:ℚ):ℚ:=S2Num J*old1Num (J+2*2)*w12Num (J+2*2)
def rawDen14 (J:ℚ):ℚ:=S2Den J*old1Den (J+2*2)*w12Den (J+2*2)
def num14 (J:ℚ):ℚ:=7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J^2 + 36*J + 137)*(2288*J^4 + 82368*J^3 + 1102088*J^2 + 6493968*J + 14216495)
def den14 (J:ℚ):ℚ:=10796138496*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def factor14 (J:ℚ):ℚ:=8160*(J + 4)*(J + 5)*(J + 6)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 27)*(2*J + 33)
def cancel14 (J:ℚ):ℚ:=(2*J + 11)/16

def term15 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum15 (J:ℚ):ℚ:=S3Num J*old1Num (J+2*3)*w13Num (J+2*3)
def rawDen15 (J:ℚ):ℚ:=S3Den J*old1Den (J+2*3)*w13Den (J+2*3)
def num15 (J:ℚ):ℚ:=-7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J^2 + 44*J + 217)*(44*J^2 + 880*J + 4241)
def den15 (J:ℚ):ℚ:=1245708288*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 29)*(2*J + 33)
def factor15 (J:ℚ):ℚ:=70720*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 31)
def cancel15 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)*(2*J + 15)/64

def term16 (J:ℚ):ℚ:=ancestor J 1 4
def rawNum16 (J:ℚ):ℚ:=S4Num J*old1Num (J+2*4)*w14Num (J+2*4)
def rawDen16 (J:ℚ):ℚ:=S4Den J*old1Den (J+2*4)*w14Den (J+2*4)
def num16 (J:ℚ):ℚ:=7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J^2 + 52*J + 313)
def den16 (J:ℚ):ℚ:=452984832*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 33)
def factor16 (J:ℚ):ℚ:=194480*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)
def cancel16 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 19)/128

def term17 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum17 (J:ℚ):ℚ:=S0Num J*old2Num (J+2*0)*w20Num (J+2*0)
def rawDen17 (J:ℚ):ℚ:=S0Den J*old2Den (J+2*0)*w20Den (J+2*0)
def num17 (J:ℚ):ℚ:=35*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2*(32*J^4 + 768*J^3 + 5852*J^2 + 14928*J + 11513)
def den17 (J:ℚ):ℚ:=622854144*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor17 (J:ℚ):ℚ:=141440*(J + 4)*(J + 5)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 7)*(2*J + 23)*(2*J + 31)*(2*J + 33)
def cancel17 (J:ℚ):ℚ:=1/128

def term18 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum18 (J:ℚ):ℚ:=S1Num J*old2Num (J+2*1)*w21Num (J+2*1)
def rawDen18 (J:ℚ):ℚ:=S1Den J*old2Den (J+2*1)*w21Den (J+2*1)
def num18 (J:ℚ):ℚ:=-35*(J + 1)*(J + 2)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(52*J^2 + 884*J + 3657)*(32*J^4 + 1024*J^3 + 11228*J^2 + 48576*J + 71433)
def den18 (J:ℚ):ℚ:=2699034624*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def factor18 (J:ℚ):ℚ:=32640*(J + 4)*(J + 5)*(J + 6)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 27)*(2*J + 33)
def cancel18 (J:ℚ):ℚ:=(2*J + 9)/128

def term19 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum19 (J:ℚ):ℚ:=S2Num J*old2Num (J+2*2)*w22Num (J+2*2)
def rawDen19 (J:ℚ):ℚ:=S2Den J*old2Den (J+2*2)*w22Den (J+2*2)
def num19 (J:ℚ):ℚ:=35*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(52*J^2 + 988*J + 4593)*(32*J^4 + 1280*J^3 + 18140*J^2 + 106800*J + 222201)
def den19 (J:ℚ):ℚ:=2699034624*(J + 5)*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def factor19 (J:ℚ):ℚ:=32640*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 31)
def cancel19 (J:ℚ):ℚ:=(2*J + 11)*(2*J + 13)/128

def term20 (J:ℚ):ℚ:=ancestor J 2 3
def rawNum20 (J:ℚ):ℚ:=S3Num J*old2Num (J+2*3)*w23Num (J+2*3)
def rawDen20 (J:ℚ):ℚ:=S3Den J*old2Den (J+2*3)*w23Den (J+2*3)
def num20 (J:ℚ):ℚ:=-35*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 13)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(32*J^4 + 1536*J^3 + 26588*J^2 + 195744*J + 519113)
def den20 (J:ℚ):ℚ:=622854144*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 31)*(2*J + 33)
def factor20 (J:ℚ):ℚ:=141440*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 8)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel20 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)*(2*J + 15)*(2*J + 17)/32

def term21 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum21 (J:ℚ):ℚ:=S0Num J*old3Num (J+2*0)*w30Num (J+2*0)
def rawDen21 (J:ℚ):ℚ:=S0Den J*old3Den (J+2*0)*w30Den (J+2*0)
def num21 (J:ℚ):ℚ:=35*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(64*J^6 + 2688*J^5 + 42952*J^4 + 324576*J^3 + 1184386*J^2 + 1983324*J + 1197531)
def den21 (J:ℚ):ℚ:=37486592*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def factor21 (J:ℚ):ℚ:=2350080*(J + 4)*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 19)*(2*J + 27)*(2*J + 33)
def cancel21 (J:ℚ):ℚ:=3/32

def term22 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum22 (J:ℚ):ℚ:=S1Num J*old3Num (J+2*1)*w31Num (J+2*1)
def rawDen22 (J:ℚ):ℚ:=S1Den J*old3Den (J+2*1)*w31Den (J+2*1)
def num22 (J:ℚ):ℚ:=-7*(J + 1)*(J + 2)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(60*J^2 + 1080*J + 4817)*(64*J^6 + 3456*J^5 + 73672*J^4 + 785952*J^3 + 4393090*J^2 + 12217572*J + 13275675)
def den22 (J:ℚ):ℚ:=56229888*(J + 5)*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def factor22 (J:ℚ):ℚ:=1566720*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 31)
def cancel22 (J:ℚ):ℚ:=15*(2*J + 9)*(2*J + 11)/16

def term23 (J:ℚ):ℚ:=ancestor J 3 2
def rawNum23 (J:ℚ):ℚ:=S2Num J*old3Num (J+2*2)*w32Num (J+2*2)
def rawDen23 (J:ℚ):ℚ:=S2Den J*old3Den (J+2*2)*w32Den (J+2*2)
def num23 (J:ℚ):ℚ:=35*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 9)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(64*J^6 + 4224*J^5 + 112072*J^4 + 1523808*J^3 + 11168770*J^2 + 41867628*J + 62864235)
def den23 (J:ℚ):ℚ:=37486592*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def factor23 (J:ℚ):ℚ:=2350080*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel23 (J:ℚ):ℚ:=3*(2*J + 11)*(2*J + 13)*(2*J + 15)/16

def term24 (J:ℚ):ℚ:=ancestor J 4 0
def rawNum24 (J:ℚ):ℚ:=S0Num J*old4Num (J+2*0)*w40Num (J+2*0)
def rawDen24 (J:ℚ):ℚ:=S0Den J*old4Den (J+2*0)*w40Den (J+2*0)
def num24 (J:ℚ):ℚ:=49*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)
def den24 (J:ℚ):ℚ:=56229888*(J + 5)*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def factor24 (J:ℚ):ℚ:=1566720*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 19)*(2*J + 21)*(2*J + 31)
def cancel24 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)

def term25 (J:ℚ):ℚ:=ancestor J 4 1
def rawNum25 (J:ℚ):ℚ:=S1Num J*old4Num (J+2*1)*w41Num (J+2*1)
def rawDen25 (J:ℚ):ℚ:=S1Den J*old4Den (J+2*1)*w41Den (J+2*1)
def num25 (J:ℚ):ℚ:=-49*(J + 1)*(J + 2)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(1280*J^8 + 102400*J^7 + 3447360*J^6 + 63481600*J^5 + 696159072*J^4 + 4639962880*J^3 + 18336171400*J^2 + 39306852000*J + 35048850543)
def den25 (J:ℚ):ℚ:=56229888*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def factor25 (J:ℚ):ℚ:=1566720*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel25 (J:ℚ):ℚ:=8*(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)

def term26 (J:ℚ):ℚ:=gain J*headRatio J
def rawNum26 (J:ℚ):ℚ:=gNum J*hNum J
def rawDen26 (J:ℚ):ℚ:=gDen J*hDen J
def num26 (J:ℚ):ℚ:=49*(2*J + 13)*(2*J + 15)*(2*J + 17)*(512*J^10 + 46080*J^9 + 1782400*J^8 + 38753280*J^7 + 520443840*J^6 + 4474382976*J^5 + 24749927824*J^4 + 86455738944*J^3 + 181609862822*J^2 + 206014023468*J + 95081327775)
def den26 (J:ℚ):ℚ:=2715648*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def factor26 (J:ℚ):ℚ:=32440320*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel26 (J:ℚ):ℚ:=192*(J + 3)*(J + 4)
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
