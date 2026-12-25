import AdS4CFT3.MellinOddKKFourthRadialChargeFiveAllWaves
import AdS4CFT3.MellinOddKKFourthRadialClosedSource
import AdS4CFT3.MellinOddRRAllOddChargeFiveThirdTree
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
/-!
# Actual original inward-4, charge-5 primary residue data

Retain every true prior physical ancestor and the original
bare poles, radial weight, spin displacement weight and true
normalized transfer. The final target is independently obtained
from the original residue and the absolute Ward head.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (X Y angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialClosedSource (reducedFour)
noncomputable section

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>angularDifference (9/2) J
  | 2=>simplified (9/2) J
  | 3=>closed (9/2) J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 0
  | 0,1=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 1
  | 0,2=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 2
  | 0,3=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 3
  | 0,4=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 4
  | 1,0=>X3 (11/2) J
  | 1,1=>wave1 (11/2) J
  | 1,2=>wave2 (11/2) J
  | 1,3=>W3 J
  | 2,0=>highest (13/2) J
  | 2,1=>middle (13/2) J
  | 2,2=>lowest J
  | 3,0=>X (15/2) J
  | 3,1=>Y J
  | _,_=>0

def raw (J:ℚ):ℚ:=radialProduct (9/2) J 4*reducedFour (9/2) J
def ancestor (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct (9/2) J k*older (J+2*k) i*wave (J+2*k) i k
def residue (J:ℚ):ℚ:=raw J-∑i∈range 4,∑k∈range (4-i+1),ancestor J i k

def gain (J:ℚ):ℚ:=(32*J + 176)*(1280*J^8 + 81920*J^7 + 2157120*J^6 + 30141440*J^5 + 240946272*J^4 + 1113426944*J^3 + 2886531208*J^2 + 3825830016*J + 1975114575)/((J + 4)*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(11*J + 33))
def headRatio (J:ℚ):ℚ:=49*(J + 3)*(J + 4)*(2*J + 13)*(2*J + 15)/(2555904*(J + 7)*(J + 8)*(2*J + 5)*(2*J + 7))

end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
