import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryParts
/-! Exact common positive polynomial denominator of the actual physical residue. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
open MellinOddKKFourthRadialChargeSevenPrimaryParts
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

def den (J:ℚ):ℚ:=61178118144*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=radialProduct (11/2) J 4*(MellinOddKKFourthRadialClosedSource.c0 (11/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J)
def rawNum0 (J:ℚ):ℚ:=RNum J*b0Num J
def rawDen0 (J:ℚ):ℚ:=RDen J*b0Den J
def num0 (J:ℚ):ℚ:=3472875*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den0 (J:ℚ):ℚ:=905216*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def factor0 (J:ℚ):ℚ:=67584*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel0 (J:ℚ):ℚ:=165/65536

def term1 (J:ℚ):ℚ:=radialProduct (11/2) J 4*(MellinOddKKFourthRadialClosedSource.c1 (11/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J)
def rawNum1 (J:ℚ):ℚ:=RNum J*b1Num J
def rawDen1 (J:ℚ):ℚ:=RDen J*b1Den J
def num1 (J:ℚ):ℚ:=23625*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den1 (J:ℚ):ℚ:=28288*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)
def factor1 (J:ℚ):ℚ:=2162688*(J + 5)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel1 (J:ℚ):ℚ:=165/2048

def term2 (J:ℚ):ℚ:=radialProduct (11/2) J 4*(MellinOddKKFourthRadialClosedSource.c2 (11/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J)
def rawNum2 (J:ℚ):ℚ:=RNum J*b2Num J
def rawDen2 (J:ℚ):ℚ:=RDen J*b2Den J
def num2 (J:ℚ):ℚ:=19845*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den2 (J:ℚ):ℚ:=155584*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)
def factor2 (J:ℚ):ℚ:=393216*(J + 5)*(J + 6)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel2 (J:ℚ):ℚ:=15/1024

def term3 (J:ℚ):ℚ:=radialProduct (11/2) J 4*(MellinOddKKFourthRadialClosedSource.c3 (11/2)*MellinOddKKSecondRadialClosedSource.poleOne (9) J)
def rawNum3 (J:ℚ):ℚ:=RNum J*b3Num J
def rawDen3 (J:ℚ):ℚ:=RDen J*b3Den J
def num3 (J:ℚ):ℚ:=441*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den3 (J:ℚ):ℚ:=19448*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)
def factor3 (J:ℚ):ℚ:=3145728*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel3 (J:ℚ):ℚ:=15/128

def term4 (J:ℚ):ℚ:=radialProduct (11/2) J 4*(MellinOddKKFourthRadialClosedSource.c4 (11/2)/(9))
def rawNum4 (J:ℚ):ℚ:=RNum J*b4Num J
def rawDen4 (J:ℚ):ℚ:=RDen J*b4Den J
def num4 (J:ℚ):ℚ:=245*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den4 (J:ℚ):ℚ:=19448*(J + 6)*(J + 7)*(J + 8)*(J + 9)
def factor4 (J:ℚ):ℚ:=3145728*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel4 (J:ℚ):ℚ:=135/128

def term5 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum5 (J:ℚ):ℚ:=S0Num J*old0Num (J+2*0)*w00Num (J+2*0)
def rawDen5 (J:ℚ):ℚ:=S0Den J*old0Den (J+2*0)*w00Den (J+2*0)
def num5 (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2
def den5 (J:ℚ):ℚ:=25165824*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def factor5 (J:ℚ):ℚ:=2431*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel5 (J:ℚ):ℚ:=1

def term6 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum6 (J:ℚ):ℚ:=S1Num J*old0Num (J+2*1)*w01Num (J+2*1)
def rawDen6 (J:ℚ):ℚ:=S1Den J*old0Den (J+2*1)*w01Den (J+2*1)
def num6 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(44*J^2 + 704*J + 2657)
def den6 (J:ℚ):ℚ:=69206016*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor6 (J:ℚ):ℚ:=884*(J + 5)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 31)*(2*J + 33)
def cancel6 (J:ℚ):ℚ:=1/4

def term7 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum7 (J:ℚ):ℚ:=S2Num J*old0Num (J+2*2)*w02Num (J+2*2)
def rawDen7 (J:ℚ):ℚ:=S2Den J*old0Den (J+2*2)*w02Den (J+2*2)
def num7 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2288*J^4 + 82368*J^3 + 1102088*J^2 + 6493968*J + 14216495)
def den7 (J:ℚ):ℚ:=599785472*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 31)
def factor7 (J:ℚ):ℚ:=102*(J + 5)*(J + 6)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 33)
def cancel7 (J:ℚ):ℚ:=1/16

def term8 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum8 (J:ℚ):ℚ:=S3Num J*old0Num (J+2*3)*w03Num (J+2*3)
def rawDen8 (J:ℚ):ℚ:=S3Den J*old0Den (J+2*3)*w03Den (J+2*3)
def num8 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(44*J^2 + 880*J + 4241)
def den8 (J:ℚ):ℚ:=69206016*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 9)*(2*J + 33)
def factor8 (J:ℚ):ℚ:=884*(J + 5)*(J + 6)^2*(J + 7)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)
def cancel8 (J:ℚ):ℚ:=(J + 6)*(2*J + 11)/64

def term9 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum9 (J:ℚ):ℚ:=S4Num J*old0Num (J+2*4)*w04Num (J+2*4)
def rawDen9 (J:ℚ):ℚ:=S4Den J*old0Den (J+2*4)*w04Den (J+2*4)
def num9 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def den9 (J:ℚ):ℚ:=25165824*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)
def factor9 (J:ℚ):ℚ:=2431*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel9 (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 8)*(2*J + 11)*(2*J + 13)*(2*J + 15)/128

def term10 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum10 (J:ℚ):ℚ:=S0Num J*old1Num (J+2*0)*w10Num (J+2*0)
def rawDen10 (J:ℚ):ℚ:=S0Den J*old1Den (J+2*0)*w10Den (J+2*0)
def num10 (J:ℚ):ℚ:=15*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)^2*(2*J^2 + 24*J + 31)
def den10 (J:ℚ):ℚ:=5767168*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor10 (J:ℚ):ℚ:=10608*(J + 5)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 23)*(2*J + 31)*(2*J + 33)
def cancel10 (J:ℚ):ℚ:=3/256

def term11 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum11 (J:ℚ):ℚ:=S1Num J*old1Num (J+2*1)*w11Num (J+2*1)
def rawDen11 (J:ℚ):ℚ:=S1Den J*old1Den (J+2*1)*w11Den (J+2*1)
def num11 (J:ℚ):ℚ:=-45*(J + 1)*(J + 2)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(2*J^2 + 32*J + 87)*(52*J^2 + 884*J + 3657)
def den11 (J:ℚ):ℚ:=74973184*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def factor11 (J:ℚ):ℚ:=816*(J + 5)*(J + 6)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 27)*(2*J + 33)
def cancel11 (J:ℚ):ℚ:=1/256

def term12 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum12 (J:ℚ):ℚ:=S2Num J*old1Num (J+2*2)*w12Num (J+2*2)
def rawDen12 (J:ℚ):ℚ:=S2Den J*old1Den (J+2*2)*w12Den (J+2*2)
def num12 (J:ℚ):ℚ:=45*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J^2 + 40*J + 159)*(52*J^2 + 988*J + 4593)
def den12 (J:ℚ):ℚ:=74973184*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 29)*(2*J + 33)
def factor12 (J:ℚ):ℚ:=816*(J + 5)*(J + 6)*(J + 7)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 31)
def cancel12 (J:ℚ):ℚ:=(2*J + 11)/256

def term13 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum13 (J:ℚ):ℚ:=S3Num J*old1Num (J+2*3)*w13Num (J+2*3)
def rawDen13 (J:ℚ):ℚ:=S3Den J*old1Den (J+2*3)*w13Den (J+2*3)
def num13 (J:ℚ):ℚ:=-15*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J^2 + 48*J + 247)
def den13 (J:ℚ):ℚ:=5767168*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 9)*(2*J + 33)
def factor13 (J:ℚ):ℚ:=10608*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)
def cancel13 (J:ℚ):ℚ:=3*(J + 6)*(2*J + 11)*(2*J + 15)/64

def term14 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum14 (J:ℚ):ℚ:=S0Num J*old2Num (J+2*0)*w20Num (J+2*0)
def rawDen14 (J:ℚ):ℚ:=S0Den J*old2Den (J+2*0)*w20Den (J+2*0)
def num14 (J:ℚ):ℚ:=135*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(40*J^4 + 1120*J^3 + 9716*J^2 + 26264*J + 20895)
def den14 (J:ℚ):ℚ:=18743296*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def factor14 (J:ℚ):ℚ:=3264*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 27)*(2*J + 33)
def cancel14 (J:ℚ):ℚ:=1/64

def term15 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum15 (J:ℚ):ℚ:=S1Num J*old2Num (J+2*1)*w21Num (J+2*1)
def rawDen15 (J:ℚ):ℚ:=S1Den J*old2Den (J+2*1)*w21Den (J+2*1)
def num15 (J:ℚ):ℚ:=-9*(J + 1)*(J + 2)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(60*J^2 + 1080*J + 4817)*(40*J^4 + 1440*J^3 + 17396*J^2 + 79848*J + 121887)
def den15 (J:ℚ):ℚ:=9371648*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 9)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def factor15 (J:ℚ):ℚ:=6528*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 31)
def cancel15 (J:ℚ):ℚ:=15/32

def term16 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum16 (J:ℚ):ℚ:=S2Num J*old2Num (J+2*2)*w22Num (J+2*2)
def rawDen16 (J:ℚ):ℚ:=S2Den J*old2Den (J+2*2)*w22Den (J+2*2)
def num16 (J:ℚ):ℚ:=135*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(40*J^4 + 1760*J^3 + 26996*J^2 + 167992*J + 363327)
def den16 (J:ℚ):ℚ:=18743296*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 7)*(2*J + 31)*(2*J + 33)
def factor16 (J:ℚ):ℚ:=3264*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel16 (J:ℚ):ℚ:=(2*J + 11)*(2*J + 13)/32

def term17 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum17 (J:ℚ):ℚ:=S0Num J*old3Num (J+2*0)*w30Num (J+2*0)
def rawDen17 (J:ℚ):ℚ:=S0Den J*old3Den (J+2*0)*w30Den (J+2*0)
def num17 (J:ℚ):ℚ:=21*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(80*J^6 + 3840*J^5 + 69296*J^4 + 579072*J^3 + 2257790*J^2 + 3946464*J + 2453175)
def den17 (J:ℚ):ℚ:=212992*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def factor17 (J:ℚ):ℚ:=287232*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 31)
def cancel17 (J:ℚ):ℚ:=45/32

def term18 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum18 (J:ℚ):ℚ:=S1Num J*old3Num (J+2*1)*w31Num (J+2*1)
def rawDen18 (J:ℚ):ℚ:=S1Den J*old3Den (J+2*1)*w31Den (J+2*1)
def num18 (J:ℚ):ℚ:=-21*(J + 1)*(J + 2)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(80*J^6 + 4800*J^5 + 112496*J^4 + 1299840*J^3 + 7721726*J^2 + 22466520*J + 25246575)
def den18 (J:ℚ):ℚ:=212992*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 7)*(2*J + 9)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def factor18 (J:ℚ):ℚ:=287232*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel18 (J:ℚ):ℚ:=45*(2*J + 11)/16

def term19 (J:ℚ):ℚ:=gain J*headRatio J
def rawNum19 (J:ℚ):ℚ:=gNum J*hNum J
def rawDen19 (J:ℚ):ℚ:=gDen J*hDen J
def num19 (J:ℚ):ℚ:=63*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(640*J^8 + 46080*J^7 + 1355136*J^6 + 20922624*J^5 + 182021808*J^4 + 898077888*J^3 + 2444380856*J^2 + 3358586736*J + 1781631513)
def den19 (J:ℚ):ℚ:=452608*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def factor19 (J:ℚ):ℚ:=135168*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel19 (J:ℚ):ℚ:=560*(J + 4)*(J + 5)
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
