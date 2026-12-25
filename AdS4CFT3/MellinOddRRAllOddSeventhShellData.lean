import AdS4CFT3.MellinOddRRAllOddSeventhRawRatio
import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
import AdS4CFT3.MellinOddRRAllOddSixthShellClear21
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryPartsWaves
/-!
# Literal Mellin s19 / physical odd τ15 source minus twenty-seven actual ancestors

The six previously evaluated independent RR physical primary heads,
the true new depth-six, depth-five and depth-four descendant waves (including
all clipped supports) and exact shape shifts enter the original
triangular residual. Its target is the independent seven-charge
tree square sum.
-/
namespace AdS4CFT3.MellinOddRRAllOddSeventhShellData
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKSixthRadialChargeThreePrimaryData (wave)
open MellinOddKKSixthRadialChargeThreePrimaryParts
noncomputable section

def deltaFive (J:ℚ):ℚ:=MellinOddRRAllOddSixthShellData.num21 J/MellinOddRRAllOddSixthShellData.den21 J

theorem delta_five {J:ℚ} (H:0≤J):
    MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddSixthTreeRatioData.ratio J=deltaFive J:=
  MellinOddRRAllOddSixthShellData.reduced21 H

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>deltaOne J
  | 2=>deltaTwo J
  | 3=>MellinOddRRAllOddFifthShellData.deltaThree J
  | 4=>MellinOddRRAllOddSixthShellData.deltaFour J
  | 5=>deltaFive J
  | _=>0

def olderNum (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>MellinOddRRAllOddFifthShellData.d1Num J
  | 2=>MellinOddRRAllOddThirdShellData.num6 J
  | 3=>MellinOddRRAllOddFourthShellData.num10 J
  | 4=>MellinOddRRAllOddFifthShellData.num15 J
  | 5=>MellinOddRRAllOddSixthShellData.num21 J
  | _=>0
def olderDen (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>MellinOddRRAllOddFifthShellData.d1Den J
  | 2=>MellinOddRRAllOddThirdShellData.den6 J
  | 3=>MellinOddRRAllOddFourthShellData.den10 J
  | 4=>MellinOddRRAllOddFifthShellData.den15 J
  | 5=>MellinOddRRAllOddSixthShellData.den21 J
  | _=>1
theorem older_frac (J:ℚ) (i:ℕ) (H:i≤5):older J i=olderNum J i/olderDen J i:=by
  interval_cases i
  · norm_num [older,olderNum,olderDen]
  · exact MellinOddRRAllOddFifthShellData.d1_exact J
  · rfl
  · rfl
  · rfl
  · rfl

def waveNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>w00Num J
  | 0,1=>w01Num J
  | 0,2=>w02Num J
  | 0,3=>w03Num J
  | 0,4=>w04Num J
  | 0,5=>w05Num J
  | 0,6=>w06Num J
  | 1,0=>w10Num J
  | 1,1=>w11Num J
  | 1,2=>w12Num J
  | 1,3=>w13Num J
  | 1,4=>w14Num J
  | 1,5=>w15Num J
  | 2,0=>w20Num J
  | 2,1=>w21Num J
  | 2,2=>w22Num J
  | 2,3=>w23Num J
  | 2,4=>w24Num J
  | 3,0=>w30Num J
  | 3,1=>w31Num J
  | 3,2=>w32Num J
  | 3,3=>w33Num J
  | 4,0=>w40Num J
  | 4,1=>w41Num J
  | 4,2=>w42Num J
  | 5,0=>w50Num J
  | 5,1=>w51Num J
  | _,_=>0
def waveDen (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>w00Den J
  | 0,1=>w01Den J
  | 0,2=>w02Den J
  | 0,3=>w03Den J
  | 0,4=>w04Den J
  | 0,5=>w05Den J
  | 0,6=>w06Den J
  | 1,0=>w10Den J
  | 1,1=>w11Den J
  | 1,2=>w12Den J
  | 1,3=>w13Den J
  | 1,4=>w14Den J
  | 1,5=>w15Den J
  | 2,0=>w20Den J
  | 2,1=>w21Den J
  | 2,2=>w22Den J
  | 2,3=>w23Den J
  | 2,4=>w24Den J
  | 3,0=>w30Den J
  | 3,1=>w31Den J
  | 3,2=>w32Den J
  | 3,3=>w33Den J
  | 4,0=>w40Den J
  | 4,1=>w41Den J
  | 4,2=>w42Den J
  | 5,0=>w50Den J
  | 5,1=>w51Den J
  | _,_=>1
theorem wave_frac (J:ℚ) (i k:ℕ) (I:i≤5) (K:k≤6-i):wave J i k=waveNum J i k/waveDen J i k:=by
  interval_cases i
  · interval_cases k
    · exact w00Eq J
    · exact w01Eq J
    · exact w02Eq J
    · exact w03Eq J
    · exact w04Eq J
    · exact w05Eq J
    · exact w06Eq J
  · interval_cases k
    · exact w10Eq J
    · exact w11Eq J
    · exact w12Eq J
    · exact w13Eq J
    · exact w14Eq J
    · exact w15Eq J
  · interval_cases k
    · exact w20Eq J
    · exact w21Eq J
    · exact w22Eq J
    · exact w23Eq J
    · exact w24Eq J
  · interval_cases k
    · exact w30Eq J
    · exact w31Eq J
    · exact w32Eq J
    · exact w33Eq J
  · interval_cases k
    · exact w40Eq J
    · exact w41Eq J
    · exact w42Eq J
  · interval_cases k
    · exact w50Eq J
    · exact w51Eq J

def ancestor (J:ℚ) (i k:ℕ):ℚ:=shapeProduct J k*older (J+2*k) i*wave (J+2*k) i k
def residual (J:ℚ):ℚ:=MellinOddRRAllOddSeventhRawRatio.ratio J-∑i∈range 6,∑k∈range (6-i+1),ancestor J i k

def rrNum (J:ℚ):ℚ:=25*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(12*J^14 + 1512*J^13 + 90662*J^12 + 3422952*J^11 + 90716066*J^10 + 1781193636*J^9 + 26663866976*J^8 + 308624744736*J^7 + 2772793293412*J^6 + 19240453423512*J^5 + 101598322639177*J^4 + 396742803878052*J^3 + 1087066269490135*J^2 + 1881144434645910*J + 1563606354932370)
def rrDen (J:ℚ):ℚ:=262144*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)
theorem rr_frac (J:ℚ):MellinOddRRAllOddSeventhRawRatio.ratio J=rrNum J/rrDen J:=by
  unfold MellinOddRRAllOddSeventhRawRatio.ratio rrNum rrDen
  congr 1 <;> ring

def headNum (J:ℚ):ℚ:=7*(J + 2)*(J + 3)*(2*J + 15)*(2*J + 17)
def headDen (J:ℚ):ℚ:=71303168*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)
theorem head_frac (J:ℚ):MellinOddKKSixthRadialChargeThreePrimaryData.headRatio J=headNum J/headDen J:=by
  unfold MellinOddKKSixthRadialChargeThreePrimaryData.headRatio headNum headDen
  congr 1 <;> ring

def treeNum (J:ℚ):ℚ:=635043840*J^24 + 137169469440*J^23 + 14386706513920*J^22 + 974558598266880*J^21 + 47831638563225600*J^20 + 1808453510131875840*J^19 + 54670547107998597120*J^18 + 1353887004712414740480*J^17 + 27918803321824876953600*J^16 + 484755620272989473341440*J^15 + 7139249160690556726149120*J^14 + 89579919407523434625761280*J^13 + 959525451326140947559219200*J^12 + 8771481926260612620932874240*J^11 + 68260272986328289172194590720*J^10 + 449981452434214040642825748480*J^9 + 2493341170050511967356457779200*J^8 + 11482904250418299271488028016640*J^7 + 43268764713221211565400288133120*J^6 + 130513660701664184297733166202880*J^5 + 305591030177283092608012490178560*J^4 + 531108134441344968190030046822400*J^3 + 638925660398334480176216457216000*J^2 + 469796123678261737520175022080000*J + 157084242563242591817910681600000
def treeDen (J:ℚ):ℚ:=3003*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem tree_frac (J:ℚ):MellinOddRRAllOddSeventhTreeRatioData.ratio J=treeNum J/treeDen J:=by
  unfold MellinOddRRAllOddSeventhTreeRatioData.ratio treeNum treeDen
  congr 1 <;> ring

def den (J:ℚ):ℚ:=773867207393280*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^3*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=MellinOddRRAllOddSeventhRawRatio.ratio J
def rawNum0 (J:ℚ):ℚ:=rrNum J
def rawDen0 (J:ℚ):ℚ:=rrDen J
def num0 (J:ℚ):ℚ:=25*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(12*J^14 + 1512*J^13 + 90662*J^12 + 3422952*J^11 + 90716066*J^10 + 1781193636*J^9 + 26663866976*J^8 + 308624744736*J^7 + 2772793293412*J^6 + 19240453423512*J^5 + 101598322639177*J^4 + 396742803878052*J^3 + 1087066269490135*J^2 + 1881144434645910*J + 1563606354932370)
def den0 (J:ℚ):ℚ:=262144*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)
def cancel0 (J:ℚ):ℚ:=1
def factor0 (J:ℚ):ℚ:=2952069120*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term1 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum1 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 0*waveNum (J+2*0) 0 0
def rawDen1 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 0*waveDen (J+2*0) 0 0
def num1 (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den1 (J:ℚ):ℚ:=773094113280*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(J + 7)*(J + 8)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel1 (J:ℚ):ℚ:=1
def factor1 (J:ℚ):ℚ:=1001*(J + 2)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term2 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum2 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 0*waveNum (J+2*1) 0 1
def rawDen2 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 0*waveDen (J+2*1) 0 1
def num2 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)*(28*J^2 + 392*J + 1137)
def den2 (J:ℚ):ℚ:=901943132160*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^3*(J + 8)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel2 (J:ℚ):ℚ:=1
def factor2 (J:ℚ):ℚ:=858*(J + 2)*(J + 5)*(J + 6)*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term3 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum3 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 0*waveNum (J+2*2) 0 2
def rawDen3 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 0*waveDen (J+2*2) 0 2
def num3 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(112*J^4 + 3584*J^3 + 41672*J^2 + 208000*J + 376455)
def den3 (J:ℚ):ℚ:=360777252864*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel3 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(2*J + 7)
def factor3 (J:ℚ):ℚ:=2145*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(J + 8)*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 19)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term4 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum4 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 0*waveNum (J+2*3) 0 3
def rawDen4 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 0*waveDen (J+2*3) 0 3
def num4 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(4928*J^6 + 266112*J^5 + 5925392*J^4 + 69613632*J^3 + 454972892*J^2 + 1567999224*J + 2225656731)
def den4 (J:ℚ):ℚ:=2976412336128*(J + 6)*(J + 7)^3*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)^2*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel4 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)
def factor4 (J:ℚ):ℚ:=260*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 8)*(J + 9)*(J + 10)*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 31)*(2*J + 33)

def term5 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum5 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 0*waveNum (J+2*4) 0 4
def rawDen5 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 0*waveDen (J+2*4) 0 4
def num5 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(112*J^4 + 4480*J^3 + 65864*J^2 + 421280*J + 989607)
def den5 (J:ℚ):ℚ:=360777252864*(J + 7)*(J + 8)*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)^2*(2*J + 29)*(2*J + 31)
def cancel5 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def factor5 (J:ℚ):ℚ:=2145*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^2*(J + 8)^2*(J + 10)*(J + 11)*(J + 12)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 33)

def term6 (J:ℚ):ℚ:=ancestor J 0 5
def rawNum6 (J:ℚ):ℚ:=shapeNum J 5*olderNum (J+2*5) 0*waveNum (J+2*5) 0 5
def rawDen6 (J:ℚ):ℚ:=shapeDen J 5*olderDen (J+2*5) 0*waveDen (J+2*5) 0 5
def num6 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(28*J^2 + 616*J + 3153)
def den6 (J:ℚ):ℚ:=901943132160*(J + 8)*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 33)
def cancel6 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 9)^2*(J + 10)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def factor6 (J:ℚ):ℚ:=858*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)

def term7 (J:ℚ):ℚ:=ancestor J 0 6
def rawNum7 (J:ℚ):ℚ:=shapeNum J 6*olderNum (J+2*6) 0*waveNum (J+2*6) 0 6
def rawDen7 (J:ℚ):ℚ:=shapeDen J 6*olderDen (J+2*6) 0*waveDen (J+2*6) 0 6
def num7 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def den7 (J:ℚ):ℚ:=773094113280*(J + 13)^2*(J + 14)*(J + 15)*(J + 17)
def cancel7 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)^2*(J + 10)*(J + 11)^2*(J + 12)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def factor7 (J:ℚ):ℚ:=1001*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^3*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 16)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term8 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum8 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 1*waveNum (J+2*0) 1 0
def rawDen8 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 1*waveDen (J+2*0) 1 0
def num8 (J:ℚ):ℚ:=(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)^2*(2*J + 17)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def den8 (J:ℚ):ℚ:=7516192768*(J + 2)*(J + 4)^2*(J + 5)*(J + 6)^3*(J + 7)^3*(J + 8)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel8 (J:ℚ):ℚ:=15*(J + 5)*(2*J + 13)
def factor8 (J:ℚ):ℚ:=102960*(J + 3)*(J + 5)*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term9 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum9 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 1*waveNum (J+2*1) 1 1
def rawDen9 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 1*waveDen (J+2*1) 1 1
def num9 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)*(36*J^2 + 540*J + 1817)*(3*J^4 + 72*J^3 + 784*J^2 + 4224*J + 7817)
def den9 (J:ℚ):ℚ:=67645734912*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^3*(J + 9)^2*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel9 (J:ℚ):ℚ:=3*(J + 7)*(2*J + 7)*(2*J + 17)
def factor9 (J:ℚ):ℚ:=11440*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 19)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term10 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum10 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 1*waveNum (J+2*2) 1 2
def rawDen10 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 1*waveDen (J+2*2) 1 2
def num10 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(3*J^4 + 96*J^3 + 1288*J^2 + 8320*J + 20025)*(528*J^4 + 17952*J^3 + 224840*J^2 + 1228216*J + 2469165)
def den10 (J:ℚ):ℚ:=124017180672*(J + 5)*(J + 6)^3*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)^2*(J + 11)^2*(2*J + 5)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel10 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 9)*(2*J + 7)*(2*J + 11)
def factor10 (J:ℚ):ℚ:=6240*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 7)*(J + 8)*(J + 9)*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 19)*(2*J + 23)*(2*J + 31)*(2*J + 33)

def term11 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum11 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 1*waveNum (J+2*3) 1 3
def rawDen11 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 1*waveDen (J+2*3) 1 3
def num11 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(3*J^4 + 120*J^3 + 1936*J^2 + 14720*J + 42633)*(528*J^4 + 20064*J^3 + 281864*J^2 + 1733864*J + 3940701)
def den11 (J:ℚ):ℚ:=124017180672*(J + 7)^3*(J + 8)^3*(J + 9)*(J + 10)*(J + 11)*(J + 12)^2*(J + 13)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def cancel11 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)
def factor11 (J:ℚ):ℚ:=6240*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 9)*(J + 10)*(J + 11)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 27)*(2*J + 33)

def term12 (J:ℚ):ℚ:=ancestor J 1 4
def rawNum12 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 1*waveNum (J+2*4) 1 4
def rawDen12 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 1*waveDen (J+2*4) 1 4
def num12 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(36*J^2 + 756*J + 3761)*(3*J^4 + 144*J^3 + 2728*J^2 + 24000*J + 80825)
def den12 (J:ℚ):ℚ:=67645734912*(J + 8)*(J + 9)^2*(J + 10)^2*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 29)*(2*J + 33)
def cancel12 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 13)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 19)
def factor12 (J:ℚ):ℚ:=11440*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^2*(J + 11)*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 31)

def term13 (J:ℚ):ℚ:=ancestor J 1 5
def rawNum13 (J:ℚ):ℚ:=shapeNum J 5*olderNum (J+2*5) 1*waveNum (J+2*5) 1 5
def rawDen13 (J:ℚ):ℚ:=shapeDen J 5*olderDen (J+2*5) 1*waveDen (J+2*5) 1 5
def num13 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(3*J^4 + 168*J^3 + 3664*J^2 + 36736*J + 140937)
def den13 (J:ℚ):ℚ:=7516192768*(J + 11)^2*(J + 12)^2*(J + 13)*(J + 14)*(J + 16)*(J + 17)*(2*J + 33)
def cancel13 (J:ℚ):ℚ:=60*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)^2*(J + 10)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 23)
def factor13 (J:ℚ):ℚ:=102960*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^3*(J + 9)^2*(J + 10)^2*(J + 13)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)

def term14 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum14 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 2*waveNum (J+2*0) 2 0
def rawDen14 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 2*waveDen (J+2*0) 2 0
def num14 (J:ℚ):ℚ:=11*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)*(2*J + 17)*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434)
def den14 (J:ℚ):ℚ:=2113929216*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^3*(J + 8)^3*(J + 9)^2*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)
def cancel14 (J:ℚ):ℚ:=(2*J + 15)*(2*J + 17)
def factor14 (J:ℚ):ℚ:=366080*(J + 4)*(J + 5)*(J + 6)*(J + 10)^2*(J + 11)^2*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 19)*(2*J + 29)*(2*J + 31)*(2*J + 33)

def term15 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum15 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 2*waveNum (J+2*1) 2 1
def rawDen15 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 2*waveDen (J+2*1) 2 1
def num15 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(44*J^2 + 704*J + 2657)*(9*J^8 + 504*J^7 + 13228*J^6 + 209832*J^5 + 2170937*J^4 + 14829724*J^3 + 64245726*J^2 + 157130540*J + 161926650)
def den15 (J:ℚ):ℚ:=528482304*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel15 (J:ℚ):ℚ:=11*(2*J + 7)*(2*J + 9)
def factor15 (J:ℚ):ℚ:=1464320*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 11)*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 23)*(2*J + 31)*(2*J + 33)

def term16 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum16 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 2*waveNum (J+2*2) 2 2
def rawDen16 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 2*waveDen (J+2*2) 2 2
def num16 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(2288*J^4 + 82368*J^3 + 1102088*J^2 + 6493968*J + 14216495)*(9*J^8 + 648*J^7 + 21292*J^6 + 414936*J^5 + 5214137*J^4 + 43005348*J^3 + 225642654*J^2 + 681101460*J + 894171450)
def den16 (J:ℚ):ℚ:=4580179968*(J + 5)*(J + 6)^2*(J + 7)^3*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)^2*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def cancel16 (J:ℚ):ℚ:=11*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)
def factor16 (J:ℚ):ℚ:=168960*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 27)*(2*J + 33)

def term17 (J:ℚ):ℚ:=ancestor J 2 3
def rawNum17 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 2*waveNum (J+2*3) 2 3
def rawDen17 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 2*waveDen (J+2*3) 2 3
def num17 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 19)*(2*J + 21)*(44*J^2 + 880*J + 4241)*(9*J^8 + 792*J^7 + 31372*J^6 + 728904*J^5 + 10832537*J^4 + 105101612*J^3 + 647570574*J^2 + 2304171100*J + 3601139850)
def den17 (J:ℚ):ℚ:=528482304*(J + 7)^2*(J + 8)^3*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def cancel17 (J:ℚ):ℚ:=11*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)*(2*J + 17)
def factor17 (J:ℚ):ℚ:=1464320*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 31)

def term18 (J:ℚ):ℚ:=ancestor J 2 4
def rawNum18 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 2*waveNum (J+2*4) 2 4
def rawDen18 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 2*waveDen (J+2*4) 2 4
def num18 (J:ℚ):ℚ:=11*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 23)*(2*J + 25)*(9*J^8 + 936*J^7 + 43468*J^6 + 1175928*J^5 + 20235737*J^4 + 226397236*J^3 + 1604551086*J^2 + 6567013700*J + 11839334250)
def den18 (J:ℚ):ℚ:=2113929216*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 15)*(J + 16)*(J + 17)*(2*J + 31)*(2*J + 33)
def cancel18 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 19)*(2*J + 21)
def factor18 (J:ℚ):ℚ:=366080*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^3*(J + 12)*(J + 13)*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term19 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum19 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 3*waveNum (J+2*0) 3 0
def rawDen19 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 3*waveDen (J+2*0) 3 0
def num19 (J:ℚ):ℚ:=65*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(2*J + 17)*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650)
def den19 (J:ℚ):ℚ:=66060288*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)^2*(J + 7)^2*(J + 8)^3*(J + 9)^2*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel19 (J:ℚ):ℚ:=(2*J + 17)/64
def factor19 (J:ℚ):ℚ:=11714560*(J + 5)^2*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(J + 12)^2*(J + 13)^2*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 23)*(2*J + 31)*(2*J + 33)

def term20 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum20 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 3*waveNum (J+2*1) 3 1
def rawDen20 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 3*waveDen (J+2*1) 3 1
def num20 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(52*J^2 + 884*J + 3657)*(3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050)
def den20 (J:ℚ):ℚ:=22020096*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)^2*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def cancel20 (J:ℚ):ℚ:=13*(2*J + 7)*(2*J + 9)/16
def factor20 (J:ℚ):ℚ:=35143680*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 19)*(2*J + 27)*(2*J + 33)

def term21 (J:ℚ):ℚ:=ancestor J 3 2
def rawNum21 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 3*waveNum (J+2*2) 3 2
def rawDen21 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 3*waveDen (J+2*2) 3 2
def num21 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 16)*(J + 17)*(2*J + 9)*(2*J + 17)*(2*J + 19)*(52*J^2 + 988*J + 4593)*(3*J^12 + 360*J^11 + 20260*J^10 + 706000*J^9 + 16934794*J^8 + 293983520*J^7 + 3779113340*J^6 + 36161872400*J^5 + 254974451853*J^4 + 1287986874120*J^3 + 4408132924800*J^2 + 9137667672000*J + 8634167561250)
def den21 (J:ℚ):ℚ:=22020096*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^3*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def cancel21 (J:ℚ):ℚ:=13*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)/4
def factor21 (J:ℚ):ℚ:=35143680*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 31)

def term22 (J:ℚ):ℚ:=ancestor J 3 3
def rawNum22 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 3*waveNum (J+2*3) 3 3
def rawDen22 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 3*waveDen (J+2*3) 3 3
def num22 (J:ℚ):ℚ:=-65*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 13)*(2*J + 21)*(2*J + 23)*(3*J^12 + 432*J^11 + 28972*J^10 + 1195680*J^9 + 33788554*J^8 + 688030656*J^7 + 10339584796*J^6 + 115390257120*J^5 + 947756804093*J^4 + 5578015635312*J^3 + 22286779067432*J^2 + 54154544203200*J + 60366912163250)
def den22 (J:ℚ):ℚ:=66060288*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)*(J + 12)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel22 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)*(2*J + 17)
def factor22 (J:ℚ):ℚ:=11714560*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)*(J + 8)*(J + 11)*(J + 12)*(J + 13)^2*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)

def term23 (J:ℚ):ℚ:=ancestor J 4 0
def rawNum23 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 4*waveNum (J+2*0) 4 0
def rawDen23 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 4*waveDen (J+2*0) 4 0
def num23 (J:ℚ):ℚ:=25*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J + 17)^2*(2*J^16 + 224*J^15 + 12176*J^14 + 424928*J^13 + 10614172*J^12 + 200409776*J^11 + 2947181240*J^10 + 34300853104*J^9 + 318045531280*J^8 + 2346955910656*J^7 + 13664723359472*J^6 + 61682706453088*J^5 + 209625271213346*J^4 + 512000862354744*J^3 + 834822544110012*J^2 + 798706926584280*J + 332355015274725)
def den23 (J:ℚ):ℚ:=458752*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)*(2*J + 31)
def cancel23 (J:ℚ):ℚ:=1/16
def factor23 (J:ℚ):ℚ:=1686896640*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 27)*(2*J + 33)

def term24 (J:ℚ):ℚ:=ancestor J 4 1
def rawNum24 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 4*waveNum (J+2*1) 4 1
def rawDen24 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 4*waveDen (J+2*1) 4 1
def num24 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 16)*(J + 17)*(2*J + 15)*(2*J + 17)*(60*J^2 + 1080*J + 4817)*(2*J^16 + 288*J^15 + 19856*J^14 + 868896*J^13 + 26967964*J^12 + 628355664*J^11 + 11348134328*J^10 + 161731471248*J^9 + 1834590115216*J^8 + 16583867324928*J^7 + 118789731186416*J^6 + 665359598487456*J^5 + 2847584559165218*J^4 + 8966364858747720*J^3 + 19497519675114300*J^2 + 26022035485593000*J + 15970326750433125)
def den24 (J:ℚ):ℚ:=688128*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def cancel24 (J:ℚ):ℚ:=5*(2*J + 7)*(2*J + 9)/2
def factor24 (J:ℚ):ℚ:=1124597760*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 31)

def term25 (J:ℚ):ℚ:=ancestor J 4 2
def rawNum25 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 4*waveNum (J+2*2) 4 2
def rawDen25 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 4*waveDen (J+2*2) 4 2
def num25 (J:ℚ):ℚ:=25*(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 19)*(2*J + 21)*(2*J^16 + 352*J^15 + 29456*J^14 + 1554784*J^13 + 57893404*J^12 + 1611072496*J^11 + 34626249848*J^10 + 585703426352*J^9 + 7871281114576*J^8 + 84226678418432*J^7 + 714342504659696*J^6 + 4744960258775264*J^5 + 24161706794675618*J^4 + 91015958413605720*J^3 + 238703638619094300*J^2 + 388514308427091000*J + 294879020062213125)
def den25 (J:ℚ):ℚ:=458752*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 5)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel25 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)
def factor25 (J:ℚ):ℚ:=1686896640*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)^2*(J + 13)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)

def term26 (J:ℚ):ℚ:=ancestor J 5 0
def rawNum26 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 5*waveNum (J+2*0) 5 0
def rawDen26 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 5*waveDen (J+2*0) 5 0
def num26 (J:ℚ):ℚ:=17*(J + 16)*(J + 17)*(2*J + 13)*(2*J + 15)*(2*J + 17)^2*(18*J^20 + 2880*J^19 + 223520*J^18 + 11174400*J^17 + 402898778*J^16 + 11115408640*J^15 + 242979311840*J^14 + 4300798681600*J^13 + 62478214192108*J^12 + 750758778140800*J^11 + 7487426210828560*J^10 + 61944000743609600*J^9 + 423241844926603378*J^8 + 2367617294799608960*J^7 + 10692687142416395280*J^6 + 38178635004544582400*J^5 + 104516870069191151343*J^4 + 209613236949104778720*J^3 + 286819811871227560800*J^2 + 236073397102667712000*J + 86829644070744789375)
def den26 (J:ℚ):ℚ:=135168*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 33)
def cancel26 (J:ℚ):ℚ:=1/4
def factor26 (J:ℚ):ℚ:=5725224960*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 16)*(J + 17)*(2*J + 19)*(2*J + 31)

def term27 (J:ℚ):ℚ:=ancestor J 5 1
def rawNum27 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 5*waveNum (J+2*1) 5 1
def rawDen27 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 5*waveDen (J+2*1) 5 1
def num27 (J:ℚ):ℚ:=-17*(J + 1)^2*(J + 2)*(2*J + 17)*(2*J + 19)*(18*J^20 + 3600*J^19 + 346640*J^18 + 21355200*J^17 + 943343738*J^16 + 31733718080*J^15 + 842681547680*J^14 + 18069662115200*J^13 + 317433377998828*J^12 + 4608535583219360*J^11 + 55535249115441520*J^10 + 555814322235832000*J^9 + 4606254926306019058*J^8 + 31394785726158324640*J^7 + 173984011091779269360*J^6 + 770477154182765665600*J^5 + 2656704469180921903983*J^4 + 6856269401005698559320*J^3 + 12420773037366771169800*J^2 + 14035936702243967532000*J + 7414100248594806939375)
def den27 (J:ℚ):ℚ:=135168*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel27 (J:ℚ):ℚ:=2*(2*J + 7)*(2*J + 9)
def factor27 (J:ℚ):ℚ:=5725224960*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)^2*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)

def term28 (J:ℚ):ℚ:=MellinOddKKSixthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddSeventhTreeRatioData.ratio J
def rawNum28 (J:ℚ):ℚ:=headNum J*treeNum J
def rawDen28 (J:ℚ):ℚ:=headDen J*treeDen J
def num28 (J:ℚ):ℚ:=95*(2*J + 15)*(2*J + 17)*(6*J^24 + 1296*J^23 + 135928*J^22 + 9207792*J^21 + 451921290*J^20 + 17086570056*J^19 + 516536437308*J^18 + 12791749981032*J^17 + 263781505117740*J^16 + 4580051861676096*J^15 + 67452815484586608*J^14 + 846366002770990752*J^13 + 9065756323149037530*J^12 + 82874422587208586616*J^11 + 644934431484241678548*J^10 + 4251499730483621798232*J^9 + 23557502770679693238405*J^8 + 108492392434685762212776*J^7 + 408810497680486546239708*J^6 + 1233114810168043053195192*J^5 + 2887274965242869776751279*J^4 + 5017998137968033528425660*J^3 + 6036676085843155145095650*J^2 + 4438712045564555708659500*J + 1484158094312757290752500)
def den28 (J:ℚ):ℚ:=27456*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(J + 16)*(J + 17)*(2*J + 3)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)
def cancel28 (J:ℚ):ℚ:=7798784*(J + 2)*(J + 3)
def factor28 (J:ℚ):ℚ:=28185722880*(J + 5)*(J + 6)*(J + 7)*(J + 8)^2*(J + 9)*(J + 10)^2*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 21)
end
end AdS4CFT3.MellinOddRRAllOddSeventhShellData
