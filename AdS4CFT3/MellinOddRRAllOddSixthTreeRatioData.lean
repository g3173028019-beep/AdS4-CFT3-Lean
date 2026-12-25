import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
import AdS4CFT3.MellinOddRRAllOddChargeSevenThirdTree
import AdS4CFT3.MellinOddRRAllOddChargeNineSecondTree
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm0
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm1
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm2
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm3
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm4
import AdS4CFT3.MellinOddRRAllOddSixthTreeNorm5
import AdS4CFT3.MellinOddRRAllOddSixthTreeLeading
/-!
# Independent six-charge square sum for Mellin s17 / physical τ13

The original normalized tree coefficients at p3,5,7,9,11,13
and their independently established free spinning Gram norms
determine the actual six contributions. No literal RR Mellin
pole coefficient occurs in this tree-side squared sum.
-/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def ratio (J:ℚ):ℚ:=(32587776*J^20 + 5214044160*J^19 + 404667760640*J^18 + 20230491340800*J^17 + 729420840452096*J^16 + 20123691494932480*J^15 + 439897521493114880*J^14 + 7786303558726451200*J^13 + 113112558276246470656*J^12 + 1359197716227004825600*J^11 + 13555476009722771537920*J^10 + 112145401154254615347200*J^9 + 766250579794160406839296*J^8 + 4286410114258645648670720*J^7 + 19358382968619199339560960*J^6 + 69119822528547657403596800*J^5 + 189220686113105874508210176*J^4 + 379490511796241662747607040*J^3 + 519267765645650255354265600*J^2 + 427394832463376911171584000*J + 157199166174286630517760000)/(693*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29))
def den (J:ℚ):ℚ:=11088*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity
def term0 (J:ℚ):ℚ:=(1:ℚ)*((1)*(MellinOddKKFifthRadialChargeThreePrimaryData.gain J))^2/MellinOddRRAllOddSixthTreeNorm0.N J
def rawNum0 (J:ℚ):ℚ:=(1:ℚ)*((1)*(49152*J^10 + 3932160*J^9 + 135946240*J^8 + 2660761600*J^7 + 32456682496*J^6 + 256210124800*J^5 + 1317084175360*J^4 + 4327262617600*J^3 + 8642294607552*J^2 + 9405787991040*J + 4194742960800))^2*(2431*(J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29))
def rawDen0 (J:ℚ):ℚ:=((1)*((J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(33*J + 66)))^2*(114688*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15))
def num0 (J:ℚ):ℚ:=221*(1536*J^10 + 122880*J^9 + 4248320*J^8 + 83148800*J^7 + 1014271328*J^6 + 8006566400*J^5 + 41158880480*J^4 + 135226956800*J^3 + 270071706486*J^2 + 293930874720*J + 131085717525)^2
def den0 (J:ℚ):ℚ:=11088*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel0 (J:ℚ):ℚ:=11264*(J + 5)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor0 (J:ℚ):ℚ:=1

def term1 (J:ℚ):ℚ:=(625/9:ℚ)*((L J)*(MellinOddKKFourthRadialChargeFivePrimaryData.gain J))^2/MellinOddRRAllOddSixthTreeNorm1.N J
def rawNum1 (J:ℚ):ℚ:=(625/9:ℚ)*((4*J + 6)*((32*J + 176)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)))^2*(21879*(J + 5)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29))
def rawDen1 (J:ℚ):ℚ:=((3*J + 6)*((J + 4)*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(11*J + 33)))^2*(409600*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 11))
def num1 (J:ℚ):ℚ:=5525*(2*J + 11)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)^2
def den1 (J:ℚ):ℚ:=1584*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel1 (J:ℚ):ℚ:=281600*(J + 5)*(2*J + 3)^2*(2*J + 11)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor1 (J:ℚ):ℚ:=7*(2*J + 21)

def term2 (J:ℚ):ℚ:=(240100/81:ℚ)*((L₇ J)*(MellinOddRRAllOddChargeSevenThirdTree.gain J))^2/MellinOddRRAllOddSixthTreeNorm2.N J
def rawNum2 (J:ℚ):ℚ:=(240100/81:ℚ)*(((4*J + 6)*(6*J + 15))*(80*(2*J + 9)*(2*J + 11)*(80*J^6 + 3840*J^5 + 69296*J^4 + 579072*J^3 + 2257790*J^2 + 3946464*J + 2453175)))^2*(5967*(J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29))
def rawDen2 (J:ℚ):ℚ:=(((3*J + 6)*(5*J + 15))*(7*(J + 4)*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 5)*(2*J + 25)*(2*J + 27)*(2*J + 29)))^2*(8192*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)*(2*J + 11))
def num2 (J:ℚ):ℚ:=270725*(2*J + 9)*(2*J + 11)*(80*J^6 + 3840*J^5 + 69296*J^4 + 579072*J^3 + 2257790*J^2 + 3946464*J + 2453175)^2
def den2 (J:ℚ):ℚ:=6*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def cancel2 (J:ℚ):ℚ:=15052800*(J + 5)*(2*J + 3)^2*(2*J + 5)^2*(2*J + 9)*(2*J + 11)*(2*J + 25)*(2*J + 27)*(2*J + 29)
def factor2 (J:ℚ):ℚ:=1848*(2*J + 21)*(2*J + 23)

def term3 (J:ℚ):ℚ:=(99225:ℚ)*((L₉ J)*(MellinOddRRAllOddChargeNineSecondTree.gain J))^2/MellinOddRRAllOddSixthTreeNorm3.N J
def rawNum3 (J:ℚ):ℚ:=(99225:ℚ)*(((4*J + 6)*(6*J + 15)*(8*J + 28))*(40*(2*J + 9)*(2*J + 11)*(48*J^4 + 1536*J^3 + 14924*J^2 + 42176*J + 34317)))^2*(2297295*(J + 5)*(2*J + 27)*(2*J + 29))
def rawDen3 (J:ℚ):ℚ:=(((3*J + 6)*(5*J + 15)*(7*J + 28))*(9*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 5)*(2*J + 27)*(2*J + 29)))^2*(65536*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)*(2*J + 9)*(2*J + 11))
def num3 (J:ℚ):ℚ:=57432375*(2*J + 7)*(2*J + 9)*(2*J + 11)*(48*J^4 + 1536*J^3 + 14924*J^2 + 42176*J + 34317)^2
def den3 (J:ℚ):ℚ:=16*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 27)*(2*J + 29)
def cancel3 (J:ℚ):ℚ:=3657830400*(J + 5)*(2*J + 3)^2*(2*J + 5)^2*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 27)*(2*J + 29)
def factor3 (J:ℚ):ℚ:=693*(2*J + 21)*(2*J + 23)*(2*J + 25)

def term4 (J:ℚ):ℚ:=(2869636:ℚ)*((L₁₁ J)*(published J 11))^2/MellinOddRRAllOddSixthTreeNorm4.N J
def rawNum4 (J:ℚ):ℚ:=(2869636:ℚ)*(((4*J + 6)*(6*J + 15)*(8*J + 28)*(10*J + 45))*((520*J + 2860)*(2*J^2 + 32*J + 43)))^2*(86837751*(J + 5)*(2*J + 29))
def rawDen4 (J:ℚ):ℚ:=(((3*J + 6)*(5*J + 15)*(7*J + 28)*(9*J + 45))*((2*J + 12)*(2*J + 29)*(22*J + 33)))^2*(16384*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11))
def num4 (J:ℚ):ℚ:=548069496975*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J^2 + 32*J + 43)^2
def den4 (J:ℚ):ℚ:=16*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 29)
def cancel4 (J:ℚ):ℚ:=442597478400*(J + 5)*(2*J + 3)^2*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 29)
def factor4 (J:ℚ):ℚ:=693*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)

def term5 (J:ℚ):ℚ:=(677352676/9:ℚ)*((L₁₃ J)*(1))^2/MellinOddRRAllOddSixthTreeNorm5.N J
def rawNum5 (J:ℚ):ℚ:=(677352676/9:ℚ)*(((4*J + 6)*(6*J + 15)*(8*J + 28)*(10*J + 45)*(12*J + 66))*(1))^2*(23880381525*(J + 5))
def rawDen5 (J:ℚ):ℚ:=(((3*J + 6)*(5*J + 15)*(7*J + 28)*(9*J + 45)*(11*J + 66))*(1))^2*(8192*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11))
def num5 (J:ℚ):ℚ:=8420340453525*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)
def den5 (J:ℚ):ℚ:=8*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 6)^2*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)
def cancel5 (J:ℚ):ℚ:=110649369600*(J + 5)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)
def factor5 (J:ℚ):ℚ:=1386*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)

theorem clearFinal {J:ℚ} (H:0≤J):den J*ratio J=(32587776*J^20 + 5214044160*J^19 + 404667760640*J^18 + 20230491340800*J^17 + 729420840452096*J^16 + 20123691494932480*J^15 + 439897521493114880*J^14 + 7786303558726451200*J^13 + 113112558276246470656*J^12 + 1359197716227004825600*J^11 + 13555476009722771537920*J^10 + 112145401154254615347200*J^9 + 766250579794160406839296*J^8 + 4286410114258645648670720*J^7 + 19358382968619199339560960*J^6 + 69119822528547657403596800*J^5 + 189220686113105874508210176*J^4 + 379490511796241662747607040*J^3 + 519267765645650255354265600*J^2 + 427394832463376911171584000*J + 157199166174286630517760000)*(16):=by
  unfold den ratio
  field_simp (disch:=positivity) <;> ring

end
end AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
