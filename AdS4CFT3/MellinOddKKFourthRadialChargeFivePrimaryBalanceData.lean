import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryParts
/-! Exact common positive polynomial denominator of the actual physical residue. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
open MellinOddKKFourthRadialChargeFivePrimaryParts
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

def den (J:ℚ):ℚ:=32388415488*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=radialProduct (9/2) J 4*(MellinOddKKFourthRadialClosedSource.c0 (9/2)*MellinOddKKFourthRadialClosedSource.poleFour (8) J)
def rawNum0 (J:ℚ):ℚ:=RNum J*b0Num J
def rawDen0 (J:ℚ):ℚ:=RDen J*b0Den J
def num0 (J:ℚ):ℚ:=128625*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den0 (J:ℚ):ℚ:=53248*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)
def factor0 (J:ℚ):ℚ:=608256*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel0 (J:ℚ):ℚ:=1485/65536

def term1 (J:ℚ):ℚ:=radialProduct (9/2) J 4*(MellinOddKKFourthRadialClosedSource.c1 (9/2)*MellinOddKKThirdRadialClosedSource.poleThree (8) J)
def rawNum1 (J:ℚ):ℚ:=RNum J*b1Num J
def rawDen1 (J:ℚ):ℚ:=RDen J*b1Den J
def num1 (J:ℚ):ℚ:=18375*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den1 (J:ℚ):ℚ:=36608*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)
def factor1 (J:ℚ):ℚ:=884736*(J + 4)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel1 (J:ℚ):ℚ:=135/4096

def term2 (J:ℚ):ℚ:=radialProduct (9/2) J 4*(MellinOddKKFourthRadialClosedSource.c2 (9/2)*MellinOddKKSecondRadialClosedSource.poleTwo (8) J)
def rawNum2 (J:ℚ):ℚ:=RNum J*b2Num J
def rawDen2 (J:ℚ):ℚ:=RDen J*b2Den J
def num2 (J:ℚ):ℚ:=1323*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den2 (J:ℚ):ℚ:=18304*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)
def factor2 (J:ℚ):ℚ:=1769472*(J + 4)*(J + 5)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel2 (J:ℚ):ℚ:=135/2048

def term3 (J:ℚ):ℚ:=radialProduct (9/2) J 4*(MellinOddKKFourthRadialClosedSource.c3 (9/2)*MellinOddKKSecondRadialClosedSource.poleOne (8) J)
def rawNum3 (J:ℚ):ℚ:=RNum J*b3Num J
def rawDen3 (J:ℚ):ℚ:=RDen J*b3Den J
def num3 (J:ℚ):ℚ:=245*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den3 (J:ℚ):ℚ:=20592*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)
def factor3 (J:ℚ):ℚ:=1572864*(J + 4)*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel3 (J:ℚ):ℚ:=15/256

def term4 (J:ℚ):ℚ:=radialProduct (9/2) J 4*(MellinOddKKFourthRadialClosedSource.c4 (9/2)/(8))
def rawNum4 (J:ℚ):ℚ:=RNum J*b4Num J
def rawDen4 (J:ℚ):ℚ:=RDen J*b4Den J
def num4 (J:ℚ):ℚ:=245*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def den4 (J:ℚ):ℚ:=41184*(J + 5)*(J + 6)*(J + 7)*(J + 8)
def factor4 (J:ℚ):ℚ:=786432*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel4 (J:ℚ):ℚ:=15/64

def term5 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum5 (J:ℚ):ℚ:=S0Num J*old0Num (J+2*0)*w00Num (J+2*0)
def rawDen5 (J:ℚ):ℚ:=S0Den J*old0Den (J+2*0)*w00Den (J+2*0)
def num5 (J:ℚ):ℚ:=(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2
def den5 (J:ℚ):ℚ:=25165824*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def factor5 (J:ℚ):ℚ:=1287*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel5 (J:ℚ):ℚ:=1

def term6 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum6 (J:ℚ):ℚ:=S1Num J*old0Num (J+2*1)*w01Num (J+2*1)
def rawDen6 (J:ℚ):ℚ:=S1Den J*old0Den (J+2*1)*w01Den (J+2*1)
def num6 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(12*J^2 + 168*J + 545)
def den6 (J:ℚ):ℚ:=18874368*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor6 (J:ℚ):ℚ:=1716*(J + 4)*(J + 10)*(J + 11)*(J + 12)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 27)*(2*J + 29)
def cancel6 (J:ℚ):ℚ:=1/4

def term7 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum7 (J:ℚ):ℚ:=S2Num J*old0Num (J+2*2)*w02Num (J+2*2)
def rawDen7 (J:ℚ):ℚ:=S2Den J*old0Den (J+2*2)*w02Den (J+2*2)
def num7 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(1584*J^4 + 50688*J^3 + 601480*J^2 + 3135616*J + 6057915)
def den7 (J:ℚ):ℚ:=415236096*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 27)
def factor7 (J:ℚ):ℚ:=78*(J + 4)*(J + 5)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 29)
def cancel7 (J:ℚ):ℚ:=1/16

def term8 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum8 (J:ℚ):ℚ:=S3Num J*old0Num (J+2*3)*w03Num (J+2*3)
def rawDen8 (J:ℚ):ℚ:=S3Den J*old0Den (J+2*3)*w03Den (J+2*3)
def num8 (J:ℚ):ℚ:=-(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(12*J^2 + 216*J + 929)
def den8 (J:ℚ):ℚ:=18874368*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 29)
def factor8 (J:ℚ):ℚ:=1716*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel8 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)/64

def term9 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum9 (J:ℚ):ℚ:=S4Num J*old0Num (J+2*4)*w04Num (J+2*4)
def rawDen9 (J:ℚ):ℚ:=S4Den J*old0Den (J+2*4)*w04Den (J+2*4)
def num9 (J:ℚ):ℚ:=(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def den9 (J:ℚ):ℚ:=25165824*(J + 9)*(J + 10)*(J + 11)*(J + 12)
def factor9 (J:ℚ):ℚ:=1287*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel9 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/128

def term10 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum10 (J:ℚ):ℚ:=S0Num J*old1Num (J+2*0)*w10Num (J+2*0)
def rawDen10 (J:ℚ):ℚ:=S0Den J*old1Den (J+2*0)*w10Den (J+2*0)
def num10 (J:ℚ):ℚ:=7*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J^2 + 20*J + 25)
def den10 (J:ℚ):ℚ:=3538944*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor10 (J:ℚ):ℚ:=9152*(J + 4)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 5)*(2*J + 7)*(2*J + 19)*(2*J + 27)*(2*J + 29)
def cancel10 (J:ℚ):ℚ:=1/64

def term11 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum11 (J:ℚ):ℚ:=S1Num J*old1Num (J+2*1)*w11Num (J+2*1)
def rawDen11 (J:ℚ):ℚ:=S1Den J*old1Den (J+2*1)*w11Den (J+2*1)
def num11 (J:ℚ):ℚ:=-7*(J + 1)*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J^2 + 28*J + 73)*(44*J^2 + 660*J + 2391)
def den11 (J:ℚ):ℚ:=12976128*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 7)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def factor11 (J:ℚ):ℚ:=2496*(J + 4)*(J + 5)*(J + 10)*(J + 11)*(J + 12)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 23)*(2*J + 29)
def cancel11 (J:ℚ):ℚ:=1/64

def term12 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum12 (J:ℚ):ℚ:=S2Num J*old1Num (J+2*2)*w12Num (J+2*2)
def rawDen12 (J:ℚ):ℚ:=S2Den J*old1Den (J+2*2)*w12Den (J+2*2)
def num12 (J:ℚ):ℚ:=7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J^2 + 36*J + 137)*(44*J^2 + 748*J + 3095)
def den12 (J:ℚ):ℚ:=12976128*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 7)*(2*J + 25)*(2*J + 29)
def factor12 (J:ℚ):ℚ:=2496*(J + 4)*(J + 5)*(J + 6)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 27)
def cancel12 (J:ℚ):ℚ:=(2*J + 11)/64

def term13 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum13 (J:ℚ):ℚ:=S3Num J*old1Num (J+2*3)*w13Num (J+2*3)
def rawDen13 (J:ℚ):ℚ:=S3Den J*old1Den (J+2*3)*w13Den (J+2*3)
def num13 (J:ℚ):ℚ:=-7*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J^2 + 44*J + 217)
def den13 (J:ℚ):ℚ:=3538944*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 29)
def factor13 (J:ℚ):ℚ:=9152*(J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel13 (J:ℚ):ℚ:=(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)*(2*J + 15)/16

def term14 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum14 (J:ℚ):ℚ:=S0Num J*old2Num (J+2*0)*w20Num (J+2*0)
def rawDen14 (J:ℚ):ℚ:=S0Den J*old2Den (J+2*0)*w20Den (J+2*0)
def num14 (J:ℚ):ℚ:=35*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(32*J^4 + 768*J^3 + 5852*J^2 + 14928*J + 11513)
def den14 (J:ℚ):ℚ:=6488064*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def factor14 (J:ℚ):ℚ:=4992*(J + 4)*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 7)*(2*J + 17)*(2*J + 23)*(2*J + 29)
def cancel14 (J:ℚ):ℚ:=1/32

def term15 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum15 (J:ℚ):ℚ:=S1Num J*old2Num (J+2*1)*w21Num (J+2*1)
def rawDen15 (J:ℚ):ℚ:=S1Den J*old2Den (J+2*1)*w21Den (J+2*1)
def num15 (J:ℚ):ℚ:=-35*(J + 1)*(J + 2)*(J + 14)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(52*J^2 + 832*J + 3291)*(32*J^4 + 1024*J^3 + 11228*J^2 + 48576*J + 71433)
def den15 (J:ℚ):ℚ:=42172416*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def factor15 (J:ℚ):ℚ:=768*(J + 4)*(J + 5)*(J + 6)*(J + 10)*(J + 11)*(J + 12)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 27)
def cancel15 (J:ℚ):ℚ:=(2*J + 9)/16

def term16 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum16 (J:ℚ):ℚ:=S2Num J*old2Num (J+2*2)*w22Num (J+2*2)
def rawDen16 (J:ℚ):ℚ:=S2Den J*old2Den (J+2*2)*w22Den (J+2*2)
def num16 (J:ℚ):ℚ:=35*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(32*J^4 + 1280*J^3 + 18140*J^2 + 106800*J + 222201)
def den16 (J:ℚ):ℚ:=6488064*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(2*J + 5)*(2*J + 7)*(2*J + 27)*(2*J + 29)
def factor16 (J:ℚ):ℚ:=4992*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel16 (J:ℚ):ℚ:=(2*J + 11)*(2*J + 13)/16

def term17 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum17 (J:ℚ):ℚ:=S0Num J*old3Num (J+2*0)*w30Num (J+2*0)
def rawDen17 (J:ℚ):ℚ:=S0Den J*old3Den (J+2*0)*w30Den (J+2*0)
def num17 (J:ℚ):ℚ:=35*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(64*J^6 + 2688*J^5 + 42952*J^4 + 324576*J^3 + 1184386*J^2 + 1983324*J + 1197531)
def den17 (J:ℚ):ℚ:=585728*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def factor17 (J:ℚ):ℚ:=55296*(J + 4)*(J + 5)*(J + 6)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 17)*(2*J + 19)*(2*J + 27)
def cancel17 (J:ℚ):ℚ:=3/8

def term18 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum18 (J:ℚ):ℚ:=S1Num J*old3Num (J+2*1)*w31Num (J+2*1)
def rawDen18 (J:ℚ):ℚ:=S1Den J*old3Den (J+2*1)*w31Den (J+2*1)
def num18 (J:ℚ):ℚ:=-35*(J + 1)*(J + 2)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(64*J^6 + 3456*J^5 + 73672*J^4 + 785952*J^3 + 4393090*J^2 + 12217572*J + 13275675)
def den18 (J:ℚ):ℚ:=585728*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 7)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor18 (J:ℚ):ℚ:=55296*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel18 (J:ℚ):ℚ:=3*(2*J + 9)*(2*J + 11)/4

def term19 (J:ℚ):ℚ:=gain J*headRatio J
def rawNum19 (J:ℚ):ℚ:=gNum J*hNum J
def rawDen19 (J:ℚ):ℚ:=gDen J*hDen J
def num19 (J:ℚ):ℚ:=49*(2*J + 11)*(2*J + 13)*(2*J + 15)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)
def den19 (J:ℚ):ℚ:=1757184*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor19 (J:ℚ):ℚ:=18432*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def cancel19 (J:ℚ):ℚ:=16*(J + 3)*(J + 4)
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
