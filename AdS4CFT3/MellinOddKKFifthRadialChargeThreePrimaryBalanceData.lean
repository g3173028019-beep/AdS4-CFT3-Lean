import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryParts
/-! Exact common positive polynomial denominator of the actual physical residue. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open MellinOddKKFifthRadialChargeThreePrimaryParts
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

def den (J:ℚ):ℚ:=12091675115520*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c0 (7/2)*MellinOddKKFifthRadialClosedSource.poleFive (8) J)
def rawNum0 (J:ℚ):ℚ:=RNum J*b0Num J
def rawDen0 (J:ℚ):ℚ:=RDen J*b0Den J
def num0 (J:ℚ):ℚ:=2679075*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den0 (J:ℚ):ℚ:=212992*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def factor0 (J:ℚ):ℚ:=56770560*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel0 (J:ℚ):ℚ:=10395/524288

def term1 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c1 (7/2)*MellinOddKKFourthRadialClosedSource.poleFour (8) J)
def rawNum1 (J:ℚ):ℚ:=RNum J*b1Num J
def rawDen1 (J:ℚ):ℚ:=RDen J*b1Den J
def num1 (J:ℚ):ℚ:=385875*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den1 (J:ℚ):ℚ:=212992*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)
def factor1 (J:ℚ):ℚ:=56770560*(J + 3)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel1 (J:ℚ):ℚ:=10395/524288

def term2 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c2 (7/2)*MellinOddKKThirdRadialClosedSource.poleThree (8) J)
def rawNum2 (J:ℚ):ℚ:=RNum J*b2Num J
def rawDen2 (J:ℚ):ℚ:=RDen J*b2Den J
def num2 (J:ℚ):ℚ:=23625*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den2 (J:ℚ):ℚ:=146432*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)
def factor2 (J:ℚ):ℚ:=82575360*(J + 3)*(J + 4)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel2 (J:ℚ):ℚ:=945/32768

def term3 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c3 (7/2)*MellinOddKKSecondRadialClosedSource.poleTwo (8) J)
def rawNum3 (J:ℚ):ℚ:=RNum J*b3Num J
def rawDen3 (J:ℚ):ℚ:=RDen J*b3Den J
def num3 (J:ℚ):ℚ:=945*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den3 (J:ℚ):ℚ:=73216*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)
def factor3 (J:ℚ):ℚ:=165150720*(J + 3)*(J + 4)*(J + 5)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel3 (J:ℚ):ℚ:=945/16384

def term4 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c4 (7/2)*MellinOddKKSecondRadialClosedSource.poleOne (8) J)
def rawNum4 (J:ℚ):ℚ:=RNum J*b4Num J
def rawDen4 (J:ℚ):ℚ:=RDen J*b4Den J
def num4 (J:ℚ):ℚ:=35*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den4 (J:ℚ):ℚ:=27456*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)
def factor4 (J:ℚ):ℚ:=440401920*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel4 (J:ℚ):ℚ:=315/2048

def term5 (J:ℚ):ℚ:=radialProduct (7/2) J 5*(MellinOddKKFifthRadialClosedSource.c5 (7/2)/(8))
def rawNum5 (J:ℚ):ℚ:=RNum J*b5Num J
def rawDen5 (J:ℚ):ℚ:=RDen J*b5Den J
def num5 (J:ℚ):ℚ:=7*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den5 (J:ℚ):ℚ:=18304*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)
def factor5 (J:ℚ):ℚ:=660602880*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel5 (J:ℚ):ℚ:=945/512

def term6 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum6 (J:ℚ):ℚ:=S0Num J*old0Num (J+2*0)*w00Num (J+2*0)
def rawDen6 (J:ℚ):ℚ:=S0Den J*old0Den (J+2*0)*w00Den (J+2*0)
def num6 (J:ℚ):ℚ:=(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)
def den6 (J:ℚ):ℚ:=4026531840*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def factor6 (J:ℚ):ℚ:=3003*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel6 (J:ℚ):ℚ:=1

def term7 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum7 (J:ℚ):ℚ:=S1Num J*old0Num (J+2*1)*w01Num (J+2*1)
def rawDen7 (J:ℚ):ℚ:=S1Den J*old0Den (J+2*1)*w01Den (J+2*1)
def num7 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(28*J^2 + 364*J + 1023)
def den7 (J:ℚ):ℚ:=5637144576*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def factor7 (J:ℚ):ℚ:=2145*(J + 3)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel7 (J:ℚ):ℚ:=1/4

def term8 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum8 (J:ℚ):ℚ:=S2Num J*old0Num (J+2*2)*w02Num (J+2*2)
def rawDen8 (J:ℚ):ℚ:=S2Den J*old0Den (J+2*2)*w02Den (J+2*2)
def num8 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(112*J^4 + 3360*J^3 + 36952*J^2 + 176280*J + 307795)
def den8 (J:ℚ):ℚ:=2818572288*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor8 (J:ℚ):ℚ:=4290*(J + 3)*(J + 4)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 27)*(2*J + 29)
def cancel8 (J:ℚ):ℚ:=(J + 4)*(2*J + 7)/16

def term9 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum9 (J:ℚ):ℚ:=S3Num J*old0Num (J+2*3)*w03Num (J+2*3)
def rawDen9 (J:ℚ):ℚ:=S3Den J*old0Den (J+2*3)*w03Den (J+2*3)
def num9 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(112*J^4 + 3808*J^3 + 47704*J^2 + 260712*J + 524499)
def den9 (J:ℚ):ℚ:=2818572288*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 25)*(2*J + 27)
def factor9 (J:ℚ):ℚ:=4290*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 29)
def cancel9 (J:ℚ):ℚ:=(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)/64

def term10 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum10 (J:ℚ):ℚ:=S4Num J*old0Num (J+2*4)*w04Num (J+2*4)
def rawDen10 (J:ℚ):ℚ:=S4Den J*old0Den (J+2*4)*w04Den (J+2*4)
def num10 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(28*J^2 + 532*J + 2367)
def den10 (J:ℚ):ℚ:=5637144576*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 29)
def factor10 (J:ℚ):ℚ:=2145*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 8)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel10 (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/256

def term11 (J:ℚ):ℚ:=ancestor J 0 5
def rawNum11 (J:ℚ):ℚ:=S5Num J*old0Num (J+2*5)*w05Num (J+2*5)
def rawDen11 (J:ℚ):ℚ:=S5Den J*old0Den (J+2*5)*w05Den (J+2*5)
def num11 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def den11 (J:ℚ):ℚ:=4026531840*(J + 11)*(J + 12)*(J + 13)
def factor11 (J:ℚ):ℚ:=3003*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel11 (J:ℚ):ℚ:=(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)/256

def term12 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum12 (J:ℚ):ℚ:=S0Num J*old1Num (J+2*0)*w10Num (J+2*0)
def rawDen12 (J:ℚ):ℚ:=S0Den J*old1Den (J+2*0)*w10Den (J+2*0)
def num12 (J:ℚ):ℚ:=5*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)^2*(2*J^2 + 16*J + 19)
def den12 (J:ℚ):ℚ:=469762048*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def factor12 (J:ℚ):ℚ:=25740*(J + 3)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel12 (J:ℚ):ℚ:=3*(2*J + 13)/4

def term13 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum13 (J:ℚ):ℚ:=S1Num J*old1Num (J+2*1)*w11Num (J+2*1)
def rawDen13 (J:ℚ):ℚ:=S1Den J*old1Den (J+2*1)*w11Den (J+2*1)
def num13 (J:ℚ):ℚ:=-5*(J + 1)*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J^2 + 24*J + 59)*(12*J^2 + 168*J + 545)
def den13 (J:ℚ):ℚ:=352321536*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor13 (J:ℚ):ℚ:=34320*(J + 3)*(J + 4)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 19)*(2*J + 27)*(2*J + 29)
def cancel13 (J:ℚ):ℚ:=3*(2*J + 7)/16

def term14 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum14 (J:ℚ):ℚ:=S2Num J*old1Num (J+2*2)*w12Num (J+2*2)
def rawDen14 (J:ℚ):ℚ:=S2Den J*old1Den (J+2*2)*w12Den (J+2*2)
def num14 (J:ℚ):ℚ:=5*(J + 1)*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(2*J^2 + 32*J + 115)*(1584*J^4 + 50688*J^3 + 601480*J^2 + 3135616*J + 6057915)
def den14 (J:ℚ):ℚ:=7751073792*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def factor14 (J:ℚ):ℚ:=1560*(J + 3)*(J + 4)^2*(J + 5)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 23)*(2*J + 29)
def cancel14 (J:ℚ):ℚ:=3*(J + 4)*(2*J + 7)*(2*J + 11)/64

def term15 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum15 (J:ℚ):ℚ:=S3Num J*old1Num (J+2*3)*w13Num (J+2*3)
def rawDen15 (J:ℚ):ℚ:=S3Den J*old1Den (J+2*3)*w13Den (J+2*3)
def num15 (J:ℚ):ℚ:=-5*(J + 1)*(J + 2)*(J + 3)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(2*J^2 + 40*J + 187)*(12*J^2 + 216*J + 929)
def den15 (J:ℚ):ℚ:=352321536*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 25)*(2*J + 29)
def factor15 (J:ℚ):ℚ:=34320*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 27)
def cancel15 (J:ℚ):ℚ:=3*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)/256

def term16 (J:ℚ):ℚ:=ancestor J 1 4
def rawNum16 (J:ℚ):ℚ:=S4Num J*old1Num (J+2*4)*w14Num (J+2*4)
def rawDen16 (J:ℚ):ℚ:=S4Den J*old1Den (J+2*4)*w14Den (J+2*4)
def num16 (J:ℚ):ℚ:=5*(J + 1)*(J + 2)*(J + 3)*(2*J + 7)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J^2 + 48*J + 275)
def den16 (J:ℚ):ℚ:=469762048*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 29)
def factor16 (J:ℚ):ℚ:=25740*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel16 (J:ℚ):ℚ:=3*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 19)/512

def term17 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum17 (J:ℚ):ℚ:=S0Num J*old2Num (J+2*0)*w20Num (J+2*0)
def rawDen17 (J:ℚ):ℚ:=S0Den J*old2Den (J+2*0)*w20Den (J+2*0)
def num17 (J:ℚ):ℚ:=5*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)*(24*J^4 + 480*J^3 + 3140*J^2 + 7400*J + 5451)
def den17 (J:ℚ):ℚ:=132120576*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor17 (J:ℚ):ℚ:=91520*(J + 3)*(J + 4)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 27)*(2*J + 29)
def cancel17 (J:ℚ):ℚ:=3*(2*J + 15)/128

def term18 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum18 (J:ℚ):ℚ:=S1Num J*old2Num (J+2*1)*w21Num (J+2*1)
def rawDen18 (J:ℚ):ℚ:=S1Den J*old2Den (J+2*1)*w21Den (J+2*1)
def num18 (J:ℚ):ℚ:=-5*(J + 1)*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(44*J^2 + 660*J + 2391)*(24*J^4 + 672*J^3 + 6596*J^2 + 26488*J + 37035)
def den18 (J:ℚ):ℚ:=484442112*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def factor18 (J:ℚ):ℚ:=24960*(J + 3)*(J + 4)*(J + 5)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 17)*(2*J + 23)*(2*J + 29)
def cancel18 (J:ℚ):ℚ:=3*(2*J + 7)*(2*J + 9)/128

def term19 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum19 (J:ℚ):ℚ:=S2Num J*old2Num (J+2*2)*w22Num (J+2*2)
def rawDen19 (J:ℚ):ℚ:=S2Den J*old2Den (J+2*2)*w22Den (J+2*2)
def num19 (J:ℚ):ℚ:=5*(J + 1)*(J + 2)*(J + 3)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(44*J^2 + 748*J + 3095)*(24*J^4 + 864*J^3 + 11204*J^2 + 61704*J + 122155)
def den19 (J:ℚ):ℚ:=484442112*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def factor19 (J:ℚ):ℚ:=24960*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 27)
def cancel19 (J:ℚ):ℚ:=3*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)/128

def term20 (J:ℚ):ℚ:=ancestor J 2 3
def rawNum20 (J:ℚ):ℚ:=S3Num J*old2Num (J+2*3)*w23Num (J+2*3)
def rawDen20 (J:ℚ):ℚ:=S3Den J*old2Den (J+2*3)*w23Den (J+2*3)
def num20 (J:ℚ):ℚ:=-5*(J + 1)*(J + 2)*(J + 3)*(2*J + 13)*(2*J + 19)*(2*J + 21)*(24*J^4 + 1056*J^3 + 16964*J^2 + 117656*J + 297675)
def den20 (J:ℚ):ℚ:=132120576*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 27)*(2*J + 29)
def factor20 (J:ℚ):ℚ:=91520*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel20 (J:ℚ):ℚ:=3*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)*(2*J + 17)/32

def term21 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum21 (J:ℚ):ℚ:=S0Num J*old3Num (J+2*0)*w30Num (J+2*0)
def rawDen21 (J:ℚ):ℚ:=S0Den J*old3Den (J+2*0)*w30Den (J+2*0)
def num21 (J:ℚ):ℚ:=25*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J^2 + 24*J + 47)*(8*J^4 + 192*J^3 + 1508*J^2 + 4272*J + 3515)
def den21 (J:ℚ):ℚ:=17301504*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def factor21 (J:ℚ):ℚ:=698880*(J + 3)*(J + 4)*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 23)*(2*J + 29)
def cancel21 (J:ℚ):ℚ:=9*(2*J + 7)/64

def term22 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum22 (J:ℚ):ℚ:=S1Num J*old3Num (J+2*1)*w31Num (J+2*1)
def rawDen22 (J:ℚ):ℚ:=S1Den J*old3Den (J+2*1)*w31Den (J+2*1)
def num22 (J:ℚ):ℚ:=-25*(J + 1)*(J + 2)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(2*J^2 + 32*J + 103)*(52*J^2 + 832*J + 3291)*(8*J^4 + 256*J^3 + 2852*J^2 + 12864*J + 19755)
def den22 (J:ℚ):ℚ:=112459776*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def factor22 (J:ℚ):ℚ:=107520*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 27)
def cancel22 (J:ℚ):ℚ:=9*(2*J + 7)*(2*J + 9)*(2*J + 11)/32

def term23 (J:ℚ):ℚ:=ancestor J 3 2
def rawNum23 (J:ℚ):ℚ:=S2Num J*old3Num (J+2*2)*w32Num (J+2*2)
def rawDen23 (J:ℚ):ℚ:=S2Den J*old3Den (J+2*2)*w32Den (J+2*2)
def num23 (J:ℚ):ℚ:=25*(J + 1)*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 17)*(2*J + 19)*(2*J^2 + 40*J + 175)*(8*J^4 + 320*J^3 + 4580*J^2 + 27600*J + 59067)
def den23 (J:ℚ):ℚ:=17301504*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor23 (J:ℚ):ℚ:=698880*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel23 (J:ℚ):ℚ:=9*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)*(2*J + 15)/32

def term24 (J:ℚ):ℚ:=ancestor J 4 0
def rawNum24 (J:ℚ):ℚ:=S0Num J*old4Num (J+2*0)*w40Num (J+2*0)
def rawDen24 (J:ℚ):ℚ:=S0Den J*old4Den (J+2*0)*w40Den (J+2*0)
def num24 (J:ℚ):ℚ:=25*(J + 14)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(256*J^8 + 14336*J^7 + 333056*J^6 + 4153856*J^5 + 30104144*J^4 + 128510144*J^3 + 313180024*J^2 + 395710224*J + 196777305)
def den24 (J:ℚ):ℚ:=18743296*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def factor24 (J:ℚ):ℚ:=645120*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 17)*(2*J + 27)
def cancel24 (J:ℚ):ℚ:=36*(J + 2)*(J + 3)

def term25 (J:ℚ):ℚ:=ancestor J 4 1
def rawNum25 (J:ℚ):ℚ:=S1Num J*old4Num (J+2*1)*w41Num (J+2*1)
def rawDen25 (J:ℚ):ℚ:=S1Den J*old4Den (J+2*1)*w41Den (J+2*1)
def num25 (J:ℚ):ℚ:=-25*(J + 1)*(J + 2)*(2*J + 15)*(2*J + 17)*(256*J^8 + 18432*J^7 + 562432*J^6 + 9469440*J^5 + 95926864*J^4 + 597273408*J^3 + 2229074808*J^2 + 4556824560*J + 3906804825)
def den25 (J:ℚ):ℚ:=18743296*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor25 (J:ℚ):ℚ:=645120*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def cancel25 (J:ℚ):ℚ:=72*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)

def term26 (J:ℚ):ℚ:=gain J*headRatio J
def rawNum26 (J:ℚ):ℚ:=gNum J*hNum J
def rawDen26 (J:ℚ):ℚ:=gDen J*hDen J
def num26 (J:ℚ):ℚ:=7*(2*J + 13)*(2*J + 15)*(1536*J^10 + 122880*J^9 + 4248320*J^8 + 83148800*J^7 + 1014271328*J^6 + 8006566400*J^5 + 41158880480*J^4 + 135226956800*J^3 + 270071706486*J^2 + 293930874720*J + 131085717525)
def den26 (J:ℚ):ℚ:=4685824*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor26 (J:ℚ):ℚ:=2580480*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 17)*(2*J + 19)
def cancel26 (J:ℚ):ℚ:=96*(J + 2)*(J + 3)
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
