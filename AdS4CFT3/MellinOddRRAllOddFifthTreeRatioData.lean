import AdS4CFT3.MellinOddRRAllOddFifthTreeNormRatios
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddRRAllOddChargeFiveThirdTree
import AdS4CFT3.MellinOddRRAllOddChargeSevenSecondTree
/-!
# Independent five-charge actual τ15 tree-square ratio

The independently derived physical charge coefficients and
spinning free norms determine these five contributions. The
literal factored denominators are retained for exact proof.
-/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
open MellinOddRRAllOddFifthTreeNormRatios (N₀ N₁ N₂ N₃ N₄ L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def poly (J:ℚ):ℚ:=2*J^16 + 224*J^15 + 12176*J^14 + 424928*J^13 + 10614172*J^12 + 200409776*J^11 + 2947181240*J^10 + 34300853104*J^9 + 318045531280*J^8 + 2346955910656*J^7 + 13664723359472*J^6 + 61682706453088*J^5 + 209625271213346*J^4 + 512000862354744*J^3 + 834822544110012*J^2 + 798706926584280*J + 332355015274725
def ratio (J:ℚ):ℚ:=292864*poly J/(63*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25))
def den (J:ℚ):ℚ:=1008*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity

def term0 (J:ℚ):ℚ:=(MellinOddKKFourthRadialChargeThreePrimaryData.gain J)^2/N₀ J
def rawNum0 (J:ℚ):ℚ:=(1:ℚ)*((1)*(16*(256*J^8+14336*J^7+333056*J^6+4153856*J^5+30104144*J^4+   128510144*J^3+313180024*J^2+395710224*J+196777305)))^2*((1287*(J+5)*(2*J+19)*(2*J+21)*(2*J+23)*(2*J+25)))
def rawDen0 (J:ℚ):ℚ:=((1)*((9*(J+2)*(J+3)*(J+4)*(J+5)*(2*J+19)*(2*J+21)*(2*J+23)*(2*J+25))))^2*(28672*(J+9)*(J+10)*(J+11)*(J+12)*(J+13))
def num0 (J:ℚ):ℚ:=143*(256*J^8 + 14336*J^7 + 333056*J^6 + 4153856*J^5 + 30104144*J^4 + 128510144*J^3 + 313180024*J^2 + 395710224*J + 196777305)^2
def den0 (J:ℚ):ℚ:=1008*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel0 (J:ℚ):ℚ:=2304*(J + 5)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor0 (J:ℚ):ℚ:=1

def term1 (J:ℚ):ℚ:=(625/9)*(L J*MellinOddRRAllOddChargeFiveThirdTree.gain J)^2/N₁ J
def rawNum1 (J:ℚ):ℚ:=(625/9:ℚ)*((2*(2*J+3))*(32*(2*J+9)*(64*J^6+2688*J^5+42952*J^4+324576*J^3+1184386*J^2+1983324*J+1197531)))^2*((1287*(J+5)*(2*J+21)*(2*J+23)*(2*J+25)))
def rawDen1 (J:ℚ):ℚ:=((3*(J+2))*(     (5*(J+3)*(J+4)*(J+5)*(2*J+3)*(2*J+21)*(2*J+23)*(2*J+25))))^2*(8192*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+9))
def num1 (J:ℚ):ℚ:=3575*(2*J + 9)*(64*J^6 + 2688*J^5 + 42952*J^4 + 324576*J^3 + 1184386*J^2 + 1983324*J + 1197531)^2
def den1 (J:ℚ):ℚ:=18*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel1 (J:ℚ):ℚ:=102400*(J + 5)*(2*J + 3)^2*(2*J + 9)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def factor1 (J:ℚ):ℚ:=56*(2*J + 19)

def term2 (J:ℚ):ℚ:=(240100/81)*(L₇ J*MellinOddRRAllOddChargeSevenSecondTree.gain J)^2/N₂ J
def rawNum2 (J:ℚ):ℚ:=(240100/81:ℚ)*(((2*(2*J+3))*3*(2*J+5))*(24*(2*J+7)*(2*J+9)*(40*J^4+1120*J^3+9716*J^2+26264*J+20895)))^2*((6435*(J+5)*(2*J+23)*(2*J+25)))
def rawDen2 (J:ℚ):ℚ:=(((3*(J+2))*(5*(J+3)))*((7*(J+4)*(J+5)*(2*J+3)*(2*J+5)*(2*J+23)*(2*J+25))))^2*(2048*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+7)*(2*J+9))
def num2 (J:ℚ):ℚ:=35035*(2*J + 7)*(2*J + 9)*(40*J^4 + 1120*J^3 + 9716*J^2 + 26264*J + 20895)^2
def den2 (J:ℚ):ℚ:=2*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 23)*(2*J + 25)
def cancel2 (J:ℚ):ℚ:=11289600*(J + 5)*(2*J + 3)^2*(2*J + 5)^2*(2*J + 7)*(2*J + 9)*(2*J + 23)*(2*J + 25)
def factor2 (J:ℚ):ℚ:=504*(2*J + 19)*(2*J + 21)

def term3 (J:ℚ):ℚ:=(99225:ℚ)*(L₉ J*published J 9)^2/N₃ J
def rawNum3 (J:ℚ):ℚ:=(99225:ℚ)*((((2*(2*J+3))*3*(2*J+5))*4*(2*J+7))*(2*((9:ℚ)-1)*(9+2)*(9+2*J)*((2*J+3)*9+2*J^2+10*J+10)))^2*((2027025*(J+5)*(2*J+25)))
def rawDen3 (J:ℚ):ℚ:=((((3*(J+2))*(5*(J+3)))*(7*(J+4)))*((2*J+3)*9*(9+2*J+1)*(2*9+2*J+7)))^2*(8192*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+5)*(2*J+7)*(2*J+9))
def num3 (J:ℚ):ℚ:=245270025*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J^2 + 28*J + 37)^2
def den3 (J:ℚ):ℚ:=2*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 25)
def cancel3 (J:ℚ):ℚ:=14631321600*(J + 5)*(2*J + 3)^2*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 25)
def factor3 (J:ℚ):ℚ:=504*(2*J + 19)*(2*J + 21)*(2*J + 23)

def term4 (J:ℚ):ℚ:=(2869636:ℚ)*(L₁₁ J)^2/N₄ J
def rawNum4 (J:ℚ):ℚ:=(2869636:ℚ)*(((((2*(2*J+3))*3*(2*J+5))*4*(2*J+7))*5*(2*J+9))*(1))^2*((332026695*(J+5)))
def rawDen4 (J:ℚ):ℚ:=(((((3*(J+2))*(5*(J+3)))*(7*(J+4)))*(9*(J+5)))*(1))^2*(4096*(J+9)*(J+10)*(J+11)*(J+12)*(J+13)*(2*J+3)*(2*J+5)*(2*J+7)*(2*J+9))
def num4 (J:ℚ):ℚ:=60014849895*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)
def den4 (J:ℚ):ℚ:=16*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 5)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)
def cancel4 (J:ℚ):ℚ:=228614400*(J + 5)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)
def factor4 (J:ℚ):ℚ:=63*(2*J + 19)*(2*J + 21)*(2*J + 23)*(2*J + 25)

theorem clearFinal {J:ℚ} (H:0≤J):den J*ratio J=292864*poly J*(16):=by
  unfold den ratio
  field_simp (disch:=positivity) <;> ring

end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
