import AdS4CFT3.MellinOddRRAllOddThirdRawRatio
import AdS4CFT3.MellinOddRRAllOddThirdTreeRatio
import AdS4CFT3.MellinOddRRAllOddSecondShellBalance
/-!
# Exact five-ancestor relative balance at the third odd RR shell

The five terms are the actual depth-two and depth-one physical
descendants. We use a common denominator in the physical spin
domain J≥0. There is no fit or uncomputed coefficient.
-/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

def deltaOne (J:ℚ):ℚ:=15*(J + 5)*(2*J + 7)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)/(28*(J + 2)*(J + 4)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 13))

theorem delta_one (J:ℚ) (H:0≤J):MellinOddRRAllOddSecondShellBalance.headRatio J*MellinOddRRAllOddTreeRatio.ratio J=deltaOne J:=by
  unfold MellinOddRRAllOddSecondShellBalance.headRatio MellinOddRRAllOddTreeRatio.ratio MellinOddRRAllOddTreeRatio.polynomial deltaOne
  field_simp (disch:=positivity) <;> ring

def den (J:ℚ):ℚ:=43008*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)
theorem den_pos {J:ℚ} (H:0≤J):0<den J:=by
  unfold den
  positivity

def term0 (J:ℚ):ℚ:=MellinOddRRAllOddThirdRawRatio.ratio J
def num0 (J:ℚ):ℚ:=5*(2*J + 7)*(2*J + 9)*(78*J^6 + 2340*J^5 + 33721*J^4 + 284420*J^3 + 1454067*J^2 + 4219670*J + 5265214)
def den0 (J:ℚ):ℚ:=1344*(J + 2)*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(J + 8)*(J + 9)
def factor0 (J:ℚ):ℚ:=32*(J + 5)*(2*J + 3)*(2*J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)

def term1 (J:ℚ):ℚ:=highest (7/2) J
def num1 (J:ℚ):ℚ:=(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 7)^2*(2*J + 9)^2
def den1 (J:ℚ):ℚ:=2048*(J + 3)*(J + 4)^2*(J + 5)*(2*J + 13)*(2*J + 15)
def factor1 (J:ℚ):ℚ:=21*(J + 2)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 17)

def term2 (J:ℚ):ℚ:=shapeShift J*middle (7/2) (J+2)
def num2 (J:ℚ):ℚ:=-(J + 1)^2*(J + 2)*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 9)*(28*J^2 + 280*J + 681)
def den2 (J:ℚ):ℚ:=7168*(J + 3)*(J + 4)^2*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 17)
def factor2 (J:ℚ):ℚ:=6*(J + 2)*(J + 5)*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 13)*(2*J + 15)

def term3 (J:ℚ):ℚ:=shapeShift J*shapeShift (J+2)*lowest (J+4)
def num3 (J:ℚ):ℚ:=(J + 1)^2*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 11)*(2*J + 13)
def den3 (J:ℚ):ℚ:=2048*(J + 5)*(J + 6)*(J + 7)*(J + 9)*(2*J + 5)
def factor3 (J:ℚ):ℚ:=21*(J + 2)*(J + 3)*(J + 4)^2*(J + 8)*(2*J + 3)*(2*J + 13)*(2*J + 15)*(2*J + 17)

def term4 (J:ℚ):ℚ:=deltaOne J*X (9/2) J
def num4 (J:ℚ):ℚ:=15*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 9)^2*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977)
def den4 (J:ℚ):ℚ:=896*(J + 2)*(J + 4)^2*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 13)*(2*J + 17)
def factor4 (J:ℚ):ℚ:=48*(J + 3)*(J + 5)*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 15)

def term5 (J:ℚ):ℚ:=shapeShift J*deltaOne (J+2)*Y (J+2)
def num5 (J:ℚ):ℚ:=-15*(J + 1)^2*(J + 2)*(2*J + 9)*(2*J + 11)*(3*J^4 + 72*J^3 + 784*J^2 + 4224*J + 7817)
def den5 (J:ℚ):ℚ:=896*(J + 3)*(J + 4)^2*(J + 6)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 17)
def factor5 (J:ℚ):ℚ:=48*(J + 2)*(J + 5)*(J + 7)*(2*J + 5)*(2*J + 13)*(2*J + 15)

def term6 (J:ℚ):ℚ:=MellinOddRRAllOddChargeThreeSecondTree.headRatio J*MellinOddRRAllOddThirdTreeRatio.ratio J
def num6 (J:ℚ):ℚ:=11*(2*J + 7)*(2*J + 9)*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434)
def den6 (J:ℚ):ℚ:=84*(J + 2)*(J + 3)*(J + 4)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)
def factor6 (J:ℚ):ℚ:=512*(J + 4)*(J + 5)*(J + 6)*(2*J + 13)

end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
