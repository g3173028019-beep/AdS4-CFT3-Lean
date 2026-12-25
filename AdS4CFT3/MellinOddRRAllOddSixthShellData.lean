import AdS4CFT3.MellinOddRRAllOddSixthRawRatio
import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
import AdS4CFT3.MellinOddRRAllOddFifthShellClear15
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryParts
/-!
# Literal Mellin s17 / physical odd τ13 source minus twenty actual ancestors

The five previously evaluated independent RR physical primary heads,
the true new depth-five and depth-four descendant waves (including
all clipped supports) and exact shape shifts enter the original
triangular residual. Its target is the independent six-charge
tree square sum.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthShellData
open Finset
open MellinOddRRAllOddFifthShellData (shapeProduct shapeNum shapeDen shape_frac)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
open MellinOddKKFifthRadialChargeThreePrimaryParts
noncomputable section

def deltaFour (J:ℚ):ℚ:=MellinOddRRAllOddFifthShellData.num15 J/MellinOddRRAllOddFifthShellData.den15 J

theorem delta_four {J:ℚ} (H:0≤J):
    MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddFifthTreeRatioData.ratio J=deltaFour J:=
  MellinOddRRAllOddFifthShellData.reduced15 H

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>deltaOne J
  | 2=>deltaTwo J
  | 3=>MellinOddRRAllOddFifthShellData.deltaThree J
  | 4=>deltaFour J
  | _=>0

def olderNum (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>MellinOddRRAllOddFifthShellData.d1Num J
  | 2=>MellinOddRRAllOddThirdShellData.num6 J
  | 3=>MellinOddRRAllOddFourthShellData.num10 J
  | 4=>MellinOddRRAllOddFifthShellData.num15 J
  | _=>0
def olderDen (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>MellinOddRRAllOddFifthShellData.d1Den J
  | 2=>MellinOddRRAllOddThirdShellData.den6 J
  | 3=>MellinOddRRAllOddFourthShellData.den10 J
  | 4=>MellinOddRRAllOddFifthShellData.den15 J
  | _=>1
theorem older_frac (J:ℚ) (i:ℕ) (H:i≤4):older J i=olderNum J i/olderDen J i:=by
  interval_cases i
  · norm_num [older,olderNum,olderDen]
  · exact MellinOddRRAllOddFifthShellData.d1_exact J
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
  | 1,0=>w10Num J
  | 1,1=>w11Num J
  | 1,2=>w12Num J
  | 1,3=>w13Num J
  | 1,4=>w14Num J
  | 2,0=>w20Num J
  | 2,1=>w21Num J
  | 2,2=>w22Num J
  | 2,3=>w23Num J
  | 3,0=>w30Num J
  | 3,1=>w31Num J
  | 3,2=>w32Num J
  | 4,0=>w40Num J
  | 4,1=>w41Num J
  | _,_=>0
def waveDen (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>w00Den J
  | 0,1=>w01Den J
  | 0,2=>w02Den J
  | 0,3=>w03Den J
  | 0,4=>w04Den J
  | 0,5=>w05Den J
  | 1,0=>w10Den J
  | 1,1=>w11Den J
  | 1,2=>w12Den J
  | 1,3=>w13Den J
  | 1,4=>w14Den J
  | 2,0=>w20Den J
  | 2,1=>w21Den J
  | 2,2=>w22Den J
  | 2,3=>w23Den J
  | 3,0=>w30Den J
  | 3,1=>w31Den J
  | 3,2=>w32Den J
  | 4,0=>w40Den J
  | 4,1=>w41Den J
  | _,_=>1
theorem wave_frac (J:ℚ) (i k:ℕ) (I:i≤4) (K:k≤5-i):wave J i k=waveNum J i k/waveDen J i k:=by
  interval_cases i
  · interval_cases k
    · exact w00Eq J
    · exact w01Eq J
    · exact w02Eq J
    · exact w03Eq J
    · exact w04Eq J
    · exact w05Eq J
  · interval_cases k
    · exact w10Eq J
    · exact w11Eq J
    · exact w12Eq J
    · exact w13Eq J
    · exact w14Eq J
  · interval_cases k
    · exact w20Eq J
    · exact w21Eq J
    · exact w22Eq J
    · exact w23Eq J
  · interval_cases k
    · exact w30Eq J
    · exact w31Eq J
    · exact w32Eq J
  · interval_cases k
    · exact w40Eq J
    · exact w41Eq J

def ancestor (J:ℚ) (i k:ℕ):ℚ:=shapeProduct J k*older (J+2*k) i*wave (J+2*k) i k
def residual (J:ℚ):ℚ:=MellinOddRRAllOddSixthRawRatio.ratio J-∑i∈range 5,∑k∈range (5-i+1),ancestor J i k

def rrNum (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(176*J^12 + 16896*J^11 + 770838*J^10 + 22017760*J^9 + 436905908*J^8 + 6322957568*J^7 + 68240283404*J^6 + 552432226880*J^5 + 3328129371016*J^4 + 14569918279936*J^3 + 44133997668833*J^2 + 83500700409360*J + 75216579628050)
def rrDen (J:ℚ):ℚ:=32768*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)
theorem rr_frac (J:ℚ):MellinOddRRAllOddSixthRawRatio.ratio J=rrNum J/rrDen J:=by
  unfold MellinOddRRAllOddSixthRawRatio.ratio rrNum rrDen
  congr 1 <;> ring

def headNum (J:ℚ):ℚ:=21*(J + 2)*(J + 3)*(2*J + 13)*(2*J + 15)
def headDen (J:ℚ):ℚ:=13631488*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5)
theorem head_frac (J:ℚ):MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J=headNum J/headDen J:=by
  unfold MellinOddKKFifthRadialChargeThreePrimaryData.headRatio headNum headDen
  congr 1 <;> ring

def treeNum (J:ℚ):ℚ:=32587776*J^20 + 5214044160*J^19 + 404667760640*J^18 + 20230491340800*J^17 + 729420840452096*J^16 + 20123691494932480*J^15 + 439897521493114880*J^14 + 7786303558726451200*J^13 + 113112558276246470656*J^12 + 1359197716227004825600*J^11 + 13555476009722771537920*J^10 + 112145401154254615347200*J^9 + 766250579794160406839296*J^8 + 4286410114258645648670720*J^7 + 19358382968619199339560960*J^6 + 69119822528547657403596800*J^5 + 189220686113105874508210176*J^4 + 379490511796241662747607040*J^3 + 519267765645650255354265600*J^2 + 427394832463376911171584000*J + 157199166174286630517760000
def treeDen (J:ℚ):ℚ:=693*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem tree_frac (J:ℚ):MellinOddRRAllOddSixthTreeRatioData.ratio J=treeNum J/treeDen J:=by
  unfold MellinOddRRAllOddSixthTreeRatioData.ratio treeNum treeDen
  congr 1 <;> ring

def den (J:ℚ):ℚ:=930128855040*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=MellinOddRRAllOddSixthRawRatio.ratio J
def rawNum0 (J:ℚ):ℚ:=rrNum J
def rawDen0 (J:ℚ):ℚ:=rrDen J
def num0 (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(176*J^12 + 16896*J^11 + 770838*J^10 + 22017760*J^9 + 436905908*J^8 + 6322957568*J^7 + 68240283404*J^6 + 552432226880*J^5 + 3328129371016*J^4 + 14569918279936*J^3 + 44133997668833*J^2 + 83500700409360*J + 75216579628050)
def den0 (J:ℚ):ℚ:=32768*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)
def cancel0 (J:ℚ):ℚ:=1
def factor0 (J:ℚ):ℚ:=28385280*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term1 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum1 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 0*waveNum (J+2*0) 0 0
def rawDen1 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 0*waveDen (J+2*0) 0 0
def num1 (J:ℚ):ℚ:=(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)
def den1 (J:ℚ):ℚ:=4026531840*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def cancel1 (J:ℚ):ℚ:=1
def factor1 (J:ℚ):ℚ:=231*(J + 2)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term2 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum2 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 0*waveNum (J+2*1) 0 1
def rawDen2 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 0*waveDen (J+2*1) 0 1
def num2 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)^2*(28*J^2 + 364*J + 1023)
def den2 (J:ℚ):ℚ:=5637144576*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^3*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel2 (J:ℚ):ℚ:=1
def factor2 (J:ℚ):ℚ:=165*(J + 2)*(J + 5)*(J + 6)*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term3 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum3 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 0*waveNum (J+2*2) 0 2
def rawDen3 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 0*waveDen (J+2*2) 0 2
def num3 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(112*J^4 + 3360*J^3 + 36952*J^2 + 176280*J + 307795)
def den3 (J:ℚ):ℚ:=2818572288*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)^2*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel3 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(2*J + 7)
def factor3 (J:ℚ):ℚ:=330*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(J + 8)*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 27)*(2*J + 29)

def term4 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum4 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 0*waveNum (J+2*3) 0 3
def rawDen4 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 0*waveDen (J+2*3) 0 3
def num4 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(112*J^4 + 3808*J^3 + 47704*J^2 + 260712*J + 524499)
def den4 (J:ℚ):ℚ:=2818572288*(J + 6)*(J + 7)^3*(J + 8)*(J + 9)*(J + 10)*(J + 11)^2*(2*J + 25)*(2*J + 27)
def cancel4 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)
def factor4 (J:ℚ):ℚ:=330*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 8)*(J + 9)*(J + 10)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 29)

def term5 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum5 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 0*waveNum (J+2*4) 0 4
def rawDen5 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 0*waveDen (J+2*4) 0 4
def num5 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(28*J^2 + 532*J + 2367)
def den5 (J:ℚ):ℚ:=5637144576*(J + 7)*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 29)
def cancel5 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)
def factor5 (J:ℚ):ℚ:=165*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^2*(J + 8)^2*(J + 10)*(J + 11)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)

def term6 (J:ℚ):ℚ:=ancestor J 0 5
def rawNum6 (J:ℚ):ℚ:=shapeNum J 5*olderNum (J+2*5) 0*waveNum (J+2*5) 0 5
def rawDen6 (J:ℚ):ℚ:=shapeDen J 5*olderDen (J+2*5) 0*waveDen (J+2*5) 0 5
def num6 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def den6 (J:ℚ):ℚ:=4026531840*(J + 11)^2*(J + 12)*(J + 13)*(J + 15)
def cancel6 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)^2*(J + 10)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def factor6 (J:ℚ):ℚ:=231*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 14)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term7 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum7 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 1*waveNum (J+2*0) 1 0
def rawDen7 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 1*waveDen (J+2*0) 1 0
def num7 (J:ℚ):ℚ:=5*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(2*J + 15)^2*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def den7 (J:ℚ):ℚ:=234881024*(J + 2)*(J + 4)^2*(J + 5)*(J + 6)^3*(J + 7)^3*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel7 (J:ℚ):ℚ:=3*(J + 5)*(2*J + 13)
def factor7 (J:ℚ):ℚ:=3960*(J + 3)*(J + 5)*(J + 8)^2*(J + 9)^2*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)

def term8 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum8 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 1*waveNum (J+2*1) 1 1
def rawDen8 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 1*waveDen (J+2*1) 1 1
def num8 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(12*J^2 + 168*J + 545)*(3*J^4 + 72*J^3 + 784*J^2 + 4224*J + 7817)
def den8 (J:ℚ):ℚ:=176160768*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(2*J + 3)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel8 (J:ℚ):ℚ:=3*(J + 7)*(2*J + 7)
def factor8 (J:ℚ):ℚ:=5280*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 19)*(2*J + 27)*(2*J + 29)

def term9 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum9 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 1*waveNum (J+2*2) 1 2
def rawDen9 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 1*waveDen (J+2*2) 1 2
def num9 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(3*J^4 + 96*J^3 + 1288*J^2 + 8320*J + 20025)*(1584*J^4 + 50688*J^3 + 601480*J^2 + 3135616*J + 6057915)
def den9 (J:ℚ):ℚ:=3875536896*(J + 5)*(J + 6)^3*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)^2*(J + 11)*(2*J + 5)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def cancel9 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 9)*(2*J + 7)*(2*J + 11)
def factor9 (J:ℚ):ℚ:=240*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 7)*(J + 8)*(J + 9)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 23)*(2*J + 29)

def term10 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum10 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 1*waveNum (J+2*3) 1 3
def rawDen10 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 1*waveDen (J+2*3) 1 3
def num10 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(12*J^2 + 216*J + 929)*(3*J^4 + 120*J^3 + 1936*J^2 + 14720*J + 42633)
def den10 (J:ℚ):ℚ:=176160768*(J + 7)^3*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 25)*(2*J + 29)
def cancel10 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)
def factor10 (J:ℚ):ℚ:=5280*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 9)*(J + 10)*(J + 11)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 27)

def term11 (J:ℚ):ℚ:=ancestor J 1 4
def rawNum11 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 1*waveNum (J+2*4) 1 4
def rawDen11 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 1*waveDen (J+2*4) 1 4
def num11 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(3*J^4 + 144*J^3 + 2728*J^2 + 24000*J + 80825)
def den11 (J:ℚ):ℚ:=234881024*(J + 9)^2*(J + 10)^2*(J + 11)*(J + 12)*(J + 14)*(J + 15)*(2*J + 29)
def cancel11 (J:ℚ):ℚ:=6*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 13)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 19)
def factor11 (J:ℚ):ℚ:=3960*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^3*(J + 8)^2*(J + 11)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)

def term12 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum12 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 2*waveNum (J+2*0) 2 0
def rawDen12 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 2*waveDen (J+2*0) 2 0
def num12 (J:ℚ):ℚ:=11*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434)
def den12 (J:ℚ):ℚ:=16515072*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^3*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel12 (J:ℚ):ℚ:=(2*J + 15)/64
def factor12 (J:ℚ):ℚ:=56320*(J + 4)*(J + 5)*(J + 6)*(J + 9)*(J + 10)^2*(J + 11)^2*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 19)*(2*J + 27)*(2*J + 29)

def term13 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum13 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 2*waveNum (J+2*1) 2 1
def rawDen13 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 2*waveDen (J+2*1) 2 1
def num13 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(44*J^2 + 660*J + 2391)*(9*J^8 + 504*J^7 + 13228*J^6 + 209832*J^5 + 2170937*J^4 + 14829724*J^3 + 64245726*J^2 + 157130540*J + 161926650)
def den13 (J:ℚ):ℚ:=5505024*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)^2*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def cancel13 (J:ℚ):ℚ:=11*(2*J + 7)*(2*J + 9)/16
def factor13 (J:ℚ):ℚ:=168960*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 17)*(2*J + 23)*(2*J + 29)

def term14 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum14 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 2*waveNum (J+2*2) 2 2
def rawDen14 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 2*waveDen (J+2*2) 2 2
def num14 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(44*J^2 + 748*J + 3095)*(9*J^8 + 648*J^7 + 21292*J^6 + 414936*J^5 + 5214137*J^4 + 43005348*J^3 + 225642654*J^2 + 681101460*J + 894171450)
def den14 (J:ℚ):ℚ:=5505024*(J + 5)*(J + 6)^2*(J + 7)^3*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def cancel14 (J:ℚ):ℚ:=11*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)/4
def factor14 (J:ℚ):ℚ:=168960*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 27)

def term15 (J:ℚ):ℚ:=ancestor J 2 3
def rawNum15 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 2*waveNum (J+2*3) 2 3
def rawDen15 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 2*waveDen (J+2*3) 2 3
def num15 (J:ℚ):ℚ:=-11*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 13)*(2*J + 19)*(2*J + 21)*(9*J^8 + 792*J^7 + 31372*J^6 + 728904*J^5 + 10832537*J^4 + 105101612*J^3 + 647570574*J^2 + 2304171100*J + 3601139850)
def den15 (J:ℚ):ℚ:=16515072*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 13)*(J + 14)*(J + 15)*(2*J + 27)*(2*J + 29)
def cancel15 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)*(2*J + 17)
def factor15 (J:ℚ):ℚ:=56320*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)*(J + 10)*(J + 11)*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)

def term16 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum16 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 3*waveNum (J+2*0) 3 0
def rawDen16 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 3*waveDen (J+2*0) 3 0
def num16 (J:ℚ):ℚ:=65*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(2*J + 15)^2*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650)
def den16 (J:ℚ):ℚ:=688128*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 25)*(2*J + 27)
def cancel16 (J:ℚ):ℚ:=1/16
def factor16 (J:ℚ):ℚ:=1351680*(J + 5)^2*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 23)*(2*J + 29)

def term17 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum17 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 3*waveNum (J+2*1) 3 1
def rawDen17 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 3*waveDen (J+2*1) 3 1
def num17 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 14)*(J + 15)*(2*J + 13)*(2*J + 15)*(52*J^2 + 832*J + 3291)*(3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050)
def den17 (J:ℚ):ℚ:=344064*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def cancel17 (J:ℚ):ℚ:=13*(2*J + 7)*(2*J + 9)/2
def factor17 (J:ℚ):ℚ:=2703360*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 27)

def term18 (J:ℚ):ℚ:=ancestor J 3 2
def rawNum18 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 3*waveNum (J+2*2) 3 2
def rawDen18 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 3*waveDen (J+2*2) 3 2
def num18 (J:ℚ):ℚ:=65*(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 17)*(2*J + 19)*(3*J^12 + 360*J^11 + 20260*J^10 + 706000*J^9 + 16934794*J^8 + 293983520*J^7 + 3779113340*J^6 + 36161872400*J^5 + 254974451853*J^4 + 1287986874120*J^3 + 4408132924800*J^2 + 9137667672000*J + 8634167561250)
def den18 (J:ℚ):ℚ:=688128*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel18 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)
def factor18 (J:ℚ):ℚ:=1351680*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)

def term19 (J:ℚ):ℚ:=ancestor J 4 0
def rawNum19 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 4*waveNum (J+2*0) 4 0
def rawDen19 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 4*waveDen (J+2*0) 4 0
def num19 (J:ℚ):ℚ:=25*(J + 14)*(J + 15)*(2*J + 11)*(2*J + 13)*(2*J + 15)^2*(2*J^16 + 224*J^15 + 12176*J^14 + 424928*J^13 + 10614172*J^12 + 200409776*J^11 + 2947181240*J^10 + 34300853104*J^9 + 318045531280*J^8 + 2346955910656*J^7 + 13664723359472*J^6 + 61682706453088*J^5 + 209625271213346*J^4 + 512000862354744*J^3 + 834822544110012*J^2 + 798706926584280*J + 332355015274725)
def den19 (J:ℚ):ℚ:=7168*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 29)
def cancel19 (J:ℚ):ℚ:=1/4
def factor19 (J:ℚ):ℚ:=129761280*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 14)*(J + 15)*(2*J + 17)*(2*J + 27)

def term20 (J:ℚ):ℚ:=ancestor J 4 1
def rawNum20 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 4*waveNum (J+2*1) 4 1
def rawDen20 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 4*waveDen (J+2*1) 4 1
def num20 (J:ℚ):ℚ:=-25*(J + 1)^2*(J + 2)*(2*J + 15)*(2*J + 17)*(2*J^16 + 288*J^15 + 19856*J^14 + 868896*J^13 + 26967964*J^12 + 628355664*J^11 + 11348134328*J^10 + 161731471248*J^9 + 1834590115216*J^8 + 16583867324928*J^7 + 118789731186416*J^6 + 665359598487456*J^5 + 2847584559165218*J^4 + 8966364858747720*J^3 + 19497519675114300*J^2 + 26022035485593000*J + 15970326750433125)
def den20 (J:ℚ):ℚ:=7168*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel20 (J:ℚ):ℚ:=2*(2*J + 7)*(2*J + 9)
def factor20 (J:ℚ):ℚ:=129761280*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)^2*(J + 11)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)

def term21 (J:ℚ):ℚ:=MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddSixthTreeRatioData.ratio J
def rawNum21 (J:ℚ):ℚ:=headNum J*treeNum J
def rawDen21 (J:ℚ):ℚ:=headDen J*treeDen J
def num21 (J:ℚ):ℚ:=17*(2*J + 13)*(2*J + 15)*(18*J^20 + 2880*J^19 + 223520*J^18 + 11174400*J^17 + 402898778*J^16 + 11115408640*J^15 + 242979311840*J^14 + 4300798681600*J^13 + 62478214192108*J^12 + 750758778140800*J^11 + 7487426210828560*J^10 + 61944000743609600*J^9 + 423241844926603378*J^8 + 2367617294799608960*J^7 + 10692687142416395280*J^6 + 38178635004544582400*J^5 + 104516870069191151343*J^4 + 209613236949104778720*J^3 + 286819811871227560800*J^2 + 236073397102667712000*J + 86829644070744789375)
def den21 (J:ℚ):ℚ:=4224*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel21 (J:ℚ):ℚ:=2236416*(J + 2)*(J + 3)
def factor21 (J:ℚ):ℚ:=220200960*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)^2*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)
end
end AdS4CFT3.MellinOddRRAllOddSixthShellData
