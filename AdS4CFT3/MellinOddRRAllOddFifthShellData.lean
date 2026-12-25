import AdS4CFT3.MellinOddRRAllOddFifthRawRatio
import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
import AdS4CFT3.MellinOddRRAllOddFourthShellClear10
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryParts
/-!
# Physical τ15 source minus fourteen actual ancestors

Use the independently evaluated prior three RR physical
primary deltas, the true original fourth-depth p3 Ward
transfers, and the exact short shape shifts. All fraction
components remain separate from the five-charge tree target.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

def shapeProduct (J:ℚ) (k:ℕ):ℚ:=∏i∈range k,shapeShift (J+2*i)
def shapeNum (J:ℚ) (k:ℕ):ℚ:=∏i∈range k,((J+2*i+1)*(2*(J+2*i)+7)*(2*(J+2*i)+9))
def shapeDen (J:ℚ) (k:ℕ):ℚ:=∏i∈range k,(64*(J+2*i+3)*(J+2*i+4)*(J+2*i+7))

theorem shape_frac (J:ℚ) (k:ℕ):shapeProduct J k=shapeNum J k/shapeDen J k:=by
  unfold shapeProduct shapeNum shapeDen shapeShift
  rw [prod_div_distrib]

def deltaThree (J:ℚ):ℚ:=MellinOddRRAllOddFourthShellData.num10 J/MellinOddRRAllOddFourthShellData.den10 J

theorem delta_three {J:ℚ} (H:0≤J):
    MellinOddRRAllOddChargeThreeThirdTree.headRatio J*MellinOddRRAllOddFourthTreeRatioData.ratio J=deltaThree J:=
  MellinOddRRAllOddFourthShellData.reduced10 H

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>deltaOne J
  | 2=>deltaTwo J
  | 3=>deltaThree J
  | _=>0

def d1Num (J:ℚ):ℚ:=15*(J + 5)*(2*J + 7)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def d1Den (J:ℚ):ℚ:=28*(J + 2)*(J + 4)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 13)
theorem d1_exact (J:ℚ):deltaOne J=d1Num J/d1Den J:=by
  unfold deltaOne d1Num d1Den
  congr 1 <;> ring

def olderNum (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>d1Num J
  | 2=>MellinOddRRAllOddThirdShellData.num6 J
  | 3=>MellinOddRRAllOddFourthShellData.num10 J
  | _=>0
def olderDen (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>d1Den J
  | 2=>MellinOddRRAllOddThirdShellData.den6 J
  | 3=>MellinOddRRAllOddFourthShellData.den10 J
  | _=>1

theorem older_frac (J:ℚ) (i:ℕ) (H:i≤3):older J i=olderNum J i/olderDen J i:=by
  interval_cases i
  · norm_num [older,olderNum,olderDen]
  · exact d1_exact J
  · rfl
  · rfl

def waveNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>w00Num J
  | 0,1=>w01Num J
  | 0,2=>w02Num J
  | 0,3=>w03Num J
  | 0,4=>w04Num J
  | 1,0=>w10Num J
  | 1,1=>w11Num J
  | 1,2=>w12Num J
  | 1,3=>w13Num J
  | 2,0=>w20Num J
  | 2,1=>w21Num J
  | 2,2=>w22Num J
  | 3,0=>w30Num J
  | 3,1=>w31Num J
  | _,_=>0
def waveDen (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>w00Den J
  | 0,1=>w01Den J
  | 0,2=>w02Den J
  | 0,3=>w03Den J
  | 0,4=>w04Den J
  | 1,0=>w10Den J
  | 1,1=>w11Den J
  | 1,2=>w12Den J
  | 1,3=>w13Den J
  | 2,0=>w20Den J
  | 2,1=>w21Den J
  | 2,2=>w22Den J
  | 3,0=>w30Den J
  | 3,1=>w31Den J
  | _,_=>1

theorem wave_frac (J:ℚ) (i k:ℕ) (I:i≤3) (K:k≤4-i):wave J i k=waveNum J i k/waveDen J i k:=by
  interval_cases i
  · interval_cases k
    · exact w00Eq J
    · exact w01Eq J
    · exact w02Eq J
    · exact w03Eq J
    · exact w04Eq J
  · interval_cases k
    · exact w10Eq J
    · exact w11Eq J
    · exact w12Eq J
    · exact w13Eq J
  · interval_cases k
    · exact w20Eq J
    · exact w21Eq J
    · exact w22Eq J
  · interval_cases k
    · exact w30Eq J
    · exact w31Eq J

def ancestor (J:ℚ) (i k:ℕ):ℚ:=shapeProduct J k*older (J+2*k) i*wave (J+2*k) i k

def residual (J:ℚ):ℚ:=MellinOddRRAllOddFifthRawRatio.ratio J-
    ∑i∈range 4,∑k∈range (4-i+1),ancestor J i k

def rrNum (J:ℚ):ℚ:=5*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(57*J^10 + 3990*J^9 + 132745*J^8 + 2741480*J^7 + 38666471*J^6 + 387111830*J^5 + 2776708745*J^4 + 14075094740*J^3 + 48324200767*J^2 + 101901644250*J + 100828774980)
def rrDen (J:ℚ):ℚ:=12288*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
theorem rr_frac (J:ℚ):MellinOddRRAllOddFifthRawRatio.ratio J=rrNum J/rrDen J:=by
  unfold MellinOddRRAllOddFifthRawRatio.ratio MellinOddRRAllOddFifthRawRatio.poly rrNum rrDen
  congr 1 <;> ring

def headNum (J:ℚ):ℚ:=225*(J + 2)*(J + 3)*(2*J + 11)*(2*J + 13)
def headDen (J:ℚ):ℚ:=9371648*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)
theorem head_frac (J:ℚ):MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J=headNum J/headDen J:=by
  unfold MellinOddKKFourthRadialChargeThreePrimaryData.headRatio headNum headDen
  congr 1 <;> ring

def treeNum (J:ℚ):ℚ:=292864*(2*J^16 + 224*J^15 + 12176*J^14 + 424928*J^13 + 10614172*J^12 + 200409776*J^11 + 2947181240*J^10 + 34300853104*J^9 + 318045531280*J^8 + 2346955910656*J^7 + 13664723359472*J^6 + 61682706453088*J^5 + 209625271213346*J^4 + 512000862354744*J^3 + 834822544110012*J^2 + 798706926584280*J + 332355015274725)
def treeDen (J:ℚ):ℚ:=63*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem tree_frac (J:ℚ):MellinOddRRAllOddFifthTreeRatioData.ratio J=treeNum J/treeDen J:=by
  unfold MellinOddRRAllOddFifthTreeRatioData.ratio MellinOddRRAllOddFifthTreeRatioData.poly treeNum treeDen
  congr 1 <;> ring

def den (J:ℚ):ℚ:=176160768*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=MellinOddRRAllOddFifthRawRatio.ratio J
def rawNum0 (J:ℚ):ℚ:=rrNum J
def rawDen0 (J:ℚ):ℚ:=rrDen J
def num0 (J:ℚ):ℚ:=5*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(57*J^10 + 3990*J^9 + 132745*J^8 + 2741480*J^7 + 38666471*J^6 + 387111830*J^5 + 2776708745*J^4 + 14075094740*J^3 + 48324200767*J^2 + 101901644250*J + 100828774980)
def den0 (J:ℚ):ℚ:=12288*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def factor0 (J:ℚ):ℚ:=14336*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel0 (J:ℚ):ℚ:=1

def term1 (J:ℚ):ℚ:=ancestor J 0 0
def rawNum1 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 0*waveNum (J+2*0) 0 0
def rawDen1 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 0*waveDen (J+2*0) 0 0
def num1 (J:ℚ):ℚ:=(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)
def den1 (J:ℚ):ℚ:=25165824*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def factor1 (J:ℚ):ℚ:=7*(J + 2)*(J + 6)^2*(J + 7)^2*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel1 (J:ℚ):ℚ:=1

def term2 (J:ℚ):ℚ:=ancestor J 0 1
def rawNum2 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 0*waveNum (J+2*1) 0 1
def rawDen2 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 0*waveDen (J+2*1) 0 1
def num2 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(28*J^2 + 336*J + 909)
def den2 (J:ℚ):ℚ:=44040192*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def factor2 (J:ℚ):ℚ:=4*(J + 2)*(J + 5)*(J + 6)*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 15)*(2*J + 23)*(2*J + 25)
def cancel2 (J:ℚ):ℚ:=1

def term3 (J:ℚ):ℚ:=ancestor J 0 2
def rawNum3 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 0*waveNum (J+2*2) 0 2
def rawDen3 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 0*waveDen (J+2*2) 0 2
def num3 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(112*J^4 + 3136*J^3 + 32456*J^2 + 147056*J + 246023)
def den3 (J:ℚ):ℚ:=29360128*(J + 5)^2*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)^2*(2*J + 5)*(2*J + 21)*(2*J + 23)
def factor3 (J:ℚ):ℚ:=6*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 25)
def cancel3 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(2*J + 7)

def term4 (J:ℚ):ℚ:=ancestor J 0 3
def rawNum4 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 0*waveNum (J+2*3) 0 3
def rawDen4 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 0*waveDen (J+2*3) 0 3
def num4 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(J + 12)*(J + 13)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(28*J^2 + 448*J + 1693)
def den4 (J:ℚ):ℚ:=44040192*(J + 6)*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 25)
def factor4 (J:ℚ):ℚ:=4*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 8)*(J + 9)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel4 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)

def term5 (J:ℚ):ℚ:=ancestor J 0 4
def rawNum5 (J:ℚ):ℚ:=shapeNum J 4*olderNum (J+2*4) 0*waveNum (J+2*4) 0 4
def rawDen5 (J:ℚ):ℚ:=shapeDen J 4*olderDen (J+2*4) 0*waveDen (J+2*4) 0 4
def num5 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def den5 (J:ℚ):ℚ:=25165824*(J + 9)^2*(J + 10)*(J + 11)*(J + 13)
def factor5 (J:ℚ):ℚ:=7*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 7)^2*(J + 8)^2*(J + 12)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel5 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)^2*(J + 8)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)

def term6 (J:ℚ):ℚ:=ancestor J 1 0
def rawNum6 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 1*waveNum (J+2*0) 1 0
def rawDen6 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 1*waveDen (J+2*0) 1 0
def num6 (J:ℚ):ℚ:=5*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def den6 (J:ℚ):ℚ:=1835008*(J + 2)*(J + 4)^2*(J + 5)*(J + 6)^3*(J + 7)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def factor6 (J:ℚ):ℚ:=96*(J + 3)*(J + 5)*(J + 8)^2*(J + 9)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 15)*(2*J + 23)*(2*J + 25)
def cancel6 (J:ℚ):ℚ:=3*(J + 5)*(2*J + 13)/64

def term7 (J:ℚ):ℚ:=ancestor J 1 1
def rawNum7 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 1*waveNum (J+2*1) 1 1
def rawDen7 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 1*waveDen (J+2*1) 1 1
def num7 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(36*J^2 + 468*J + 1453)*(3*J^4 + 72*J^3 + 784*J^2 + 4224*J + 7817)
def den7 (J:ℚ):ℚ:=5505024*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)^2*(J + 9)*(2*J + 3)*(2*J + 17)*(2*J + 21)*(2*J + 23)
def factor7 (J:ℚ):ℚ:=32*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 15)*(2*J + 19)*(2*J + 25)
def cancel7 (J:ℚ):ℚ:=3*(J + 7)*(2*J + 7)/16

def term8 (J:ℚ):ℚ:=ancestor J 1 2
def rawNum8 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 1*waveNum (J+2*2) 1 2
def rawDen8 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 1*waveDen (J+2*2) 1 2
def num8 (J:ℚ):ℚ:=5*(J + 1)^2*(J + 2)*(J + 3)*(J + 12)*(J + 13)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(36*J^2 + 540*J + 1957)*(3*J^4 + 96*J^3 + 1288*J^2 + 8320*J + 20025)
def den8 (J:ℚ):ℚ:=5505024*(J + 5)*(J + 6)^3*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 21)*(2*J + 25)
def factor8 (J:ℚ):ℚ:=32*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 7)*(J + 8)*(J + 9)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 23)
def cancel8 (J:ℚ):ℚ:=3*(J + 3)*(J + 4)*(J + 9)*(2*J + 7)*(2*J + 11)/4

def term9 (J:ℚ):ℚ:=ancestor J 1 3
def rawNum9 (J:ℚ):ℚ:=shapeNum J 3*olderNum (J+2*3) 1*waveNum (J+2*3) 1 3
def rawDen9 (J:ℚ):ℚ:=shapeDen J 3*olderDen (J+2*3) 1*waveDen (J+2*3) 1 3
def num9 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 13)*(2*J + 17)*(2*J + 19)*(3*J^4 + 120*J^3 + 1936*J^2 + 14720*J + 42633)
def den9 (J:ℚ):ℚ:=1835008*(J + 7)^2*(J + 8)^2*(J + 9)*(J + 10)*(J + 12)*(J + 13)*(2*J + 25)
def factor9 (J:ℚ):ℚ:=96*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^3*(J + 9)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)
def cancel9 (J:ℚ):ℚ:=12*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 15)

def term10 (J:ℚ):ℚ:=ancestor J 2 0
def rawNum10 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 2*waveNum (J+2*0) 2 0
def rawDen10 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 2*waveDen (J+2*0) 2 0
def num10 (J:ℚ):ℚ:=11*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(2*J + 13)^2*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434)
def den10 (J:ℚ):ℚ:=172032*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 21)*(2*J + 23)
def factor10 (J:ℚ):ℚ:=1024*(J + 4)*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 25)
def cancel10 (J:ℚ):ℚ:=1/16

def term11 (J:ℚ):ℚ:=ancestor J 2 1
def rawNum11 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 2*waveNum (J+2*1) 2 1
def rawDen11 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 2*waveDen (J+2*1) 2 1
def num11 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 12)*(J + 13)*(2*J + 11)*(2*J + 13)*(44*J^2 + 616*J + 2125)*(9*J^8 + 504*J^7 + 13228*J^6 + 209832*J^5 + 2170937*J^4 + 14829724*J^3 + 64245726*J^2 + 157130540*J + 161926650)
def den11 (J:ℚ):ℚ:=86016*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 19)*(2*J + 21)*(2*J + 25)
def factor11 (J:ℚ):ℚ:=2048*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 23)
def cancel11 (J:ℚ):ℚ:=11*(2*J + 7)*(2*J + 9)/2

def term12 (J:ℚ):ℚ:=ancestor J 2 2
def rawNum12 (J:ℚ):ℚ:=shapeNum J 2*olderNum (J+2*2) 2*waveNum (J+2*2) 2 2
def rawDen12 (J:ℚ):ℚ:=shapeDen J 2*olderDen (J+2*2) 2*waveDen (J+2*2) 2 2
def num12 (J:ℚ):ℚ:=11*(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 15)*(2*J + 17)*(9*J^8 + 648*J^7 + 21292*J^6 + 414936*J^5 + 5214137*J^4 + 43005348*J^3 + 225642654*J^2 + 681101460*J + 894171450)
def den12 (J:ℚ):ℚ:=172032*(J + 5)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 23)*(2*J + 25)
def factor12 (J:ℚ):ℚ:=1024*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(2*J + 3)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def cancel12 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(2*J + 7)*(2*J + 11)*(2*J + 13)

def term13 (J:ℚ):ℚ:=ancestor J 3 0
def rawNum13 (J:ℚ):ℚ:=shapeNum J 0*olderNum (J+2*0) 3*waveNum (J+2*0) 3 0
def rawDen13 (J:ℚ):ℚ:=shapeDen J 0*olderDen (J+2*0) 3*waveDen (J+2*0) 3 0
def num13 (J:ℚ):ℚ:=65*(J + 12)*(J + 13)*(2*J + 9)*(2*J + 11)*(2*J + 13)^2*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650)
def den13 (J:ℚ):ℚ:=10752*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)^2*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 25)
def factor13 (J:ℚ):ℚ:=16384*(J + 5)^2*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 12)*(J + 13)*(2*J + 15)*(2*J + 23)
def cancel13 (J:ℚ):ℚ:=1/4

def term14 (J:ℚ):ℚ:=ancestor J 3 1
def rawNum14 (J:ℚ):ℚ:=shapeNum J 1*olderNum (J+2*1) 3*waveNum (J+2*1) 3 1
def rawDen14 (J:ℚ):ℚ:=shapeDen J 1*olderDen (J+2*1) 3*waveDen (J+2*1) 3 1
def num14 (J:ℚ):ℚ:=-65*(J + 1)^2*(J + 2)*(2*J + 13)*(2*J + 15)*(3*J^12 + 288*J^11 + 13132*J^10 + 374720*J^9 + 7422154*J^8 + 107065984*J^7 + 1148537756*J^6 + 9190600000*J^5 + 54164988093*J^4 + 227790772128*J^3 + 643396371912*J^2 + 1085046295680*J + 818107456050)
def den14 (J:ℚ):ℚ:=10752*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor14 (J:ℚ):ℚ:=16384*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)^2*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def cancel14 (J:ℚ):ℚ:=2*(2*J + 7)*(2*J + 9)

def term15 (J:ℚ):ℚ:=MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J*MellinOddRRAllOddFifthTreeRatioData.ratio J
def rawNum15 (J:ℚ):ℚ:=headNum J*treeNum J
def rawDen15 (J:ℚ):ℚ:=headDen J*treeDen J
def num15 (J:ℚ):ℚ:=25*(2*J + 11)*(2*J + 13)*(2*J^16 + 224*J^15 + 12176*J^14 + 424928*J^13 + 10614172*J^12 + 200409776*J^11 + 2947181240*J^10 + 34300853104*J^9 + 318045531280*J^8 + 2346955910656*J^7 + 13664723359472*J^6 + 61682706453088*J^5 + 209625271213346*J^4 + 512000862354744*J^3 + 834822544110012*J^2 + 798706926584280*J + 332355015274725)
def den15 (J:ℚ):ℚ:=224*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor15 (J:ℚ):ℚ:=786432*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)^2*(J + 9)*(2*J + 15)*(2*J + 17)
def cancel15 (J:ℚ):ℚ:=2635776*(J + 2)*(J + 3)

end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
