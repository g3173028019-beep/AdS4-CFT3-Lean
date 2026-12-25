import AdS4CFT3.MellinOddRRAllOddFourthTreeNormRatios
import AdS4CFT3.MellinOddRRAllOddChargeThreeThirdTree
import AdS4CFT3.MellinOddRRAllOddChargeFiveSecondTree
/-!
# Four exact τ13 charge contributions with original spinning Gram norms

The common denominator and its positive factors are obtained from
the actual independent tree data. No RR amplitude enters this file.
-/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
open MellinOddRRAllOddFourthTreeNormRatios (N₀ N₁ N₂ N₃ L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

def poly (J:ℚ):ℚ:=3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650
def ratio (J:ℚ):ℚ:=18304*(J+5)*poly J/(35*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)*(2*J + 21))
def den (J:ℚ):ℚ:=280*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)*(2*J + 21)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by unfold den;positivity


def term0 (J:ℚ):ℚ:=(MellinOddRRAllOddChargeThreeThirdTree.gain J)^2/N₀ J
def num0 (J:ℚ):ℚ:=429*(J + 5)*(2*J^2 + 24*J + 47)^2*(8*J^4 + 192*J^3 + 1508*J^2 + 4272*J + 3515)^2
def den0 (J:ℚ):ℚ:=70*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def factor0 (J:ℚ):ℚ:=4

def term1 (J:ℚ):ℚ:=(625/9)*(L J*MellinOddRRAllOddChargeFiveSecondTree.gain J)^2/N₁ J
def num1 (J:ℚ):ℚ:=715*(J + 5)*(2*J + 7)*(32*J^4 + 768*J^3 + 5852*J^2 + 14928*J + 11513)^2
def den1 (J:ℚ):ℚ:=8*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 19)*(2*J + 21)
def factor1 (J:ℚ):ℚ:=35*(2*J + 17)

def term2 (J:ℚ):ℚ:=(240100/81)*(L₇ J*published J 7)^2/N₂ J
def num2 (J:ℚ):ℚ:=945945*(J + 5)*(2*J + 5)*(2*J + 7)*(2*J^2 + 24*J + 31)^2
def den2 (J:ℚ):ℚ:=2*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 21)
def factor2 (J:ℚ):ℚ:=140*(2*J + 17)*(2*J + 19)

def term3 (J:ℚ):ℚ:=99225*(L₉ J)^2/N₃ J
def num3 (J:ℚ):ℚ:=120405285*(J + 5)*(2*J + 3)*(2*J + 5)*(2*J + 7)
def den3 (J:ℚ):ℚ:=8*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)
def factor3 (J:ℚ):ℚ:=35*(2*J + 17)*(2*J + 19)*(2*J + 21)

theorem clearFinal {J:ℚ} (H:0≤J):den J*ratio J=18304*(J+5)*poly J*(8):=by
  unfold den ratio
  field_simp (disch:=positivity) <;> ring

end
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
