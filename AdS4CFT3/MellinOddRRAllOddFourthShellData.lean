import AdS4CFT3.MellinOddRRAllOddFourthRawRatio
import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
import AdS4CFT3.MellinOddRRAllOddThirdShellClear6
import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-!
# True τ13 primary balance, all nine physical descendants

Four depth-three, three depth-two and two depth-one original
Ward coefficients subtract from the independently measured raw
RR shell. The target is the independent four-channel tree cut.
The exact local common factors of every term are preserved.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
noncomputable section

def deltaTwo (J:ℚ):ℚ:=MellinOddRRAllOddThirdShellData.num6 J/MellinOddRRAllOddThirdShellData.den6 J

theorem delta_two {J:ℚ} (H:0≤J):
    MellinOddRRAllOddChargeThreeSecondTree.headRatio J*MellinOddRRAllOddThirdTreeRatio.ratio J=deltaTwo J:=
  MellinOddRRAllOddThirdShellData.reduced6 H

def den (J:ℚ):ℚ:=1376256*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=(MellinOddRRAllOddFourthRawRatio.ratio J)
def num0 (J:ℚ):ℚ:=5*(2*J + 7)*(2*J + 9)*(2*J + 11)*(192*J^8 + 9216*J^7 + 210895*J^6 + 2947356*J^5 + 27205578*J^4 + 168521904*J^3 + 681861225*J^2 + 1648348524*J + 1819610960)
def den0 (J:ℚ):ℚ:=10752*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)
def factor0 (J:ℚ):ℚ:=128*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def rawNum0 (J:ℚ):ℚ:=(5*(2*J + 7)*(2*J + 9)*(2*J + 11)*(192*J^8 + 9216*J^7 + 210895*J^6 + 2947356*J^5 + 27205578*J^4 + 168521904*J^3 + 681861225*J^2 + 1648348524*J + 1819610960))
def rawDen0 (J:ℚ):ℚ:=(10752*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11))
def cancel0 (J:ℚ):ℚ:=1

def term1 (J:ℚ):ℚ:=(X3 (7/2) (J+0))
def num1 (J:ℚ):ℚ:=(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2
def den1 (J:ℚ):ℚ:=196608*(J + 3)*(J + 4)^2*(J + 5)^2*(2*J + 13)*(2*J + 15)*(2*J + 17)
def factor1 (J:ℚ):ℚ:=7*(J + 2)*(J + 6)^2*(J + 7)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 19)*(2*J + 21)
def rawNum1 (J:ℚ):ℚ:=((J + 7/2)^2*(J + 9/2)^2*(J + 11/2)^2*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11))
def rawDen1 (J:ℚ):ℚ:=(48*(2*J + 6)*(2*J + 8)^2*(2*J + 10)^2*(2*J + 12)*(2*J + 13)*(2*J + 15)*(2*J + 17))
def cancel1 (J:ℚ):ℚ:=(J + 6)/64

def term2 (J:ℚ):ℚ:=(shapeShift (J+0))*(wave1 (7/2) (J+2))
def num2 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(28*J^2 + 308*J + 795)
def den2 (J:ℚ):ℚ:=458752*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)^2*(2*J + 3)*(2*J + 17)*(2*J + 19)
def factor2 (J:ℚ):ℚ:=3*(J + 2)*(J + 5)*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 21)
def rawNum2 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*(-(J + 1)*(J + 2)*(J + 11/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(49*J + 7*(J + 2)^2 + 683/4))
def rawDen2 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(28*(2*J + 3)*(2*J + 8)*(2*J + 10)*(2*J + 12)*(2*J + 14)*(2*J + 17)*(2*J + 19))
def cancel2 (J:ℚ):ℚ:=1/16

def term3 (J:ℚ):ℚ:=(shapeShift (J+0))*(shapeShift (J+2))*(wave2 (7/2) (J+4))
def num3 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(J + 10)*(J + 11)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(28*J^2 + 364*J + 1131)
def den3 (J:ℚ):ℚ:=458752*(J + 5)^2*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 21)
def factor3 (J:ℚ):ℚ:=3*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def rawNum3 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*((J + 3)*(2*J + 11)*(2*J + 13))*((J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 10)*(J + 11)*(35*J + 7*(J + 4)^2 + 683/4))
def rawDen3 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(64*(J + 5)*(J + 6)*(J + 9))*(7*(2*J + 5)*(2*J + 7)*(2*J + 10)*(2*J + 16)*(2*J + 21))
def cancel3 (J:ℚ):ℚ:=(J + 3)*(J + 4)*(2*J + 7)/4

def term4 (J:ℚ):ℚ:=(shapeShift (J+0))*(shapeShift (J+2))*(shapeShift (J+4))*(W3 (J+6))
def num4 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 3)*(J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def den4 (J:ℚ):ℚ:=196608*(J + 7)^2*(J + 8)*(J + 9)*(J + 11)
def factor4 (J:ℚ):ℚ:=7*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)^2*(J + 10)*(2*J + 3)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def rawNum4 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*((J + 3)*(2*J + 11)*(2*J + 13))*((J + 5)*(2*J + 15)*(2*J + 17))*(-4*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6))
def rawDen4 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(64*(J + 5)*(J + 6)*(J + 9))*(64*(J + 7)*(J + 8)*(J + 11))*(3*(2*J + 7)*(2*J + 9)*(2*J + 11))
def cancel4 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)

def term5 (J:ℚ):ℚ:=(deltaOne (J+0))*(highest (9/2) (J+0))
def num5 (J:ℚ):ℚ:=15*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def den5 (J:ℚ):ℚ:=57344*(J + 2)*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 7)*(2*J + 3)*(2*J + 13)*(2*J + 17)*(2*J + 19)
def factor5 (J:ℚ):ℚ:=24*(J + 3)*(J + 5)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 15)*(2*J + 21)
def rawNum5 (J:ℚ):ℚ:=(15*(J + 5)*(2*J + 7)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977))*((J + 9/2)^2*(J + 11/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11))
def rawDen5 (J:ℚ):ℚ:=(28*(J + 2)*(J + 4)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 13))*(8*(2*J + 8)*(2*J + 10)^2*(2*J + 12)*(2*J + 17)*(2*J + 19))
def cancel5 (J:ℚ):ℚ:=(J + 5)/16

def term6 (J:ℚ):ℚ:=(shapeShift (J+0))*(deltaOne (J+2))*(middle (9/2) (J+2))
def num6 (J:ℚ):ℚ:=-5*(J + 1)^2*(J + 2)*(J + 10)*(J + 11)*(2*J + 9)*(2*J + 11)*(6*J + 31)*(6*J + 41)*(3*J^4 + 72*J^3 + 784*J^2 + 4224*J + 7817)
def den6 (J:ℚ):ℚ:=86016*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 17)*(2*J + 21)
def factor6 (J:ℚ):ℚ:=16*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 19)
def rawNum6 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*(15*(J + 7)*(2*J + 11)*(1856*J + 3*(J + 2)^4 + 48*(J + 2)^3 + 424*(J + 2)^2 + 5689))*(-(J + 1)*(J + 2)*(J + 10)*(J + 11)*(144*J + 18*(J + 2)^2 + 1127/2))
def rawDen6 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(28*(J + 4)*(J + 6)*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 17))*(18*(2*J + 3)*(2*J + 10)*(2*J + 14)*(2*J + 21))
def cancel6 (J:ℚ):ℚ:=3*(J + 7)*(2*J + 7)/2

def term7 (J:ℚ):ℚ:=(shapeShift (J+0))*(shapeShift (J+2))*(deltaOne (J+4))*(lowest (J+4))
def num7 (J:ℚ):ℚ:=15*(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 13)*(2*J + 15)*(3*J^4 + 96*J^3 + 1288*J^2 + 8320*J + 20025)
def den7 (J:ℚ):ℚ:=57344*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(J + 10)*(J + 11)*(2*J + 5)*(2*J + 21)
def factor7 (J:ℚ):ℚ:=24*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 7)*(J + 9)*(2*J + 3)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def rawNum7 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*((J + 3)*(2*J + 11)*(2*J + 13))*(15*(J + 9)*(2*J + 15)*(1856*J + 3*(J + 4)^4 + 48*(J + 4)^3 + 424*(J + 4)^2 + 9401))*(2*(J + 1)*(J + 2)*(J + 3)*(J + 4))
def rawDen7 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(64*(J + 5)*(J + 6)*(J + 9))*(28*(J + 6)*(J + 8)*(J + 10)*(J + 11)*(2*J + 11)*(2*J + 21))*((2*J + 5)*(2*J + 7))
def cancel7 (J:ℚ):ℚ:=2*(J + 3)*(J + 4)*(J + 9)*(2*J + 7)*(2*J + 11)

def term8 (J:ℚ):ℚ:=(deltaTwo (J+0))*(X (11/2) (J+0))
def num8 (J:ℚ):ℚ:=11*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 11)^2*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434)
def den8 (J:ℚ):ℚ:=2688*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)*(2*J + 21)
def factor8 (J:ℚ):ℚ:=512*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(J + 10)*(J + 11)*(2*J + 13)*(2*J + 19)
def rawNum8 (J:ℚ):ℚ:=(11*(2*J + 7)*(2*J + 9)*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434))*((J + 11/2)^2*(J + 10)*(J + 11))
def rawDen8 (J:ℚ):ℚ:=(84*(J + 2)*(J + 3)*(J + 4)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17))*(2*(2*J + 10)*(2*J + 12)*(2*J + 21))
def cancel8 (J:ℚ):ℚ:=1/4

def term9 (J:ℚ):ℚ:=(shapeShift (J+0))*(deltaTwo (J+2))*(Y (J+2))
def num9 (J:ℚ):ℚ:=-11*(J + 1)^2*(J + 2)*(2*J + 11)*(2*J + 13)*(9*J^8 + 504*J^7 + 13228*J^6 + 209832*J^5 + 2170937*J^4 + 14829724*J^3 + 64245726*J^2 + 157130540*J + 161926650)
def den9 (J:ℚ):ℚ:=2688*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 19)*(2*J + 21)
def factor9 (J:ℚ):ℚ:=512*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def rawNum9 (J:ℚ):ℚ:=((J + 1)*(2*J + 7)*(2*J + 9))*(11*(2*J + 11)*(2*J + 13)*(23097700*J + 9*(J + 2)^8 + 360*(J + 2)^7 + 7180*(J + 2)^6 + 89400*(J + 2)^5 + 735257*(J + 2)^4 + 4005140*(J + 2)^3 + 13435470*(J + 2)^2 + 61010834))*(-2*(J + 1)*(J + 2))
def rawDen9 (J:ℚ):ℚ:=(64*(J + 3)*(J + 4)*(J + 7))*(84*(J + 4)*(J + 5)*(J + 6)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 19)*(2*J + 21))*(2*J + 3)
def cancel9 (J:ℚ):ℚ:=2*(2*J + 7)*(2*J + 9)

def term10 (J:ℚ):ℚ:=(MellinOddRRAllOddChargeThreeThirdTree.headRatio J)*(MellinOddRRAllOddFourthTreeRatioData.ratio J)
def num10 (J:ℚ):ℚ:=65*(2*J + 9)*(2*J + 11)*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650)
def den10 (J:ℚ):ℚ:=336*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def factor10 (J:ℚ):ℚ:=4096*(J + 5)^2*(J + 6)*(J + 7)^2*(2*J + 13)*(2*J + 15)
def rawNum10 (J:ℚ):ℚ:=(25*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 11))*(18304*(J + 5)*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650))
def rawDen10 (J:ℚ):ℚ:=(67584*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 5))*(35*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)*(2*J + 21))
def cancel10 (J:ℚ):ℚ:=7040*(J + 2)*(J + 3)*(J + 5)

end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
