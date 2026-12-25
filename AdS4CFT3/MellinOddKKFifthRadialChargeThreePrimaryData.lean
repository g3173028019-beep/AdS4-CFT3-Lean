import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryDataLegacyWave
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeAllWaves
import AdS4CFT3.MellinOddKKFifthRadialClosedSource
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveAllWaves
/-!
# Actual original inward-5, charge-3 primary residue data

Retain every true prior physical ancestor and the original
bare poles, radial weight, spin displacement weight and true
normalized transfer. The final target is independently obtained
from the original residue and the absolute Ward head.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (X Y angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialClosedSource (reducedFive)
noncomputable section

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>angularDifference (7/2) J
  | 2=>simplified (7/2) J
  | 3=>closed (7/2) J
  | 4=>MellinOddKKFourthRadialChargeThreePrimaryData.gain J*MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKFifthRadialChargeThreeAllWaves.W J k
  | i+1,k=>MellinOddKKFourthRadialChargeFivePrimaryData.wave J i k

def raw (J:ℚ):ℚ:=radialProduct (7/2) J 5*reducedFive (7/2) J
def ancestor (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct (7/2) J k*older (J+2*k) i*wave (J+2*k) i k
def residue (J:ℚ):ℚ:=raw J-∑i∈range 5,∑k∈range (5-i+1),ancestor J i k

def gain (J:ℚ):ℚ:=(49152*J^10 + 3932160*J^9 + 135946240*J^8 + 2660761600*J^7 + 32456682496*J^6 + 256210124800*J^5 + 1317084175360*J^4 + 4327262617600*J^3 + 8642294607552*J^2 + 9405787991040*J + 4194742960800)/((J + 3)*(J + 4)*(J + 5)*(J + 6)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(33*J + 66))
def headRatio (J:ℚ):ℚ:=21*(J + 2)*(J + 3)*(2*J + 13)*(2*J + 15)/(13631488*(J + 7)*(J + 8)*(2*J + 3)*(2*J + 5))

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
