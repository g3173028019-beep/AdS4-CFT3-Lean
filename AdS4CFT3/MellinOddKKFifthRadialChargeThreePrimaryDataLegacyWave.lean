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

def legacyWave (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 0
  | 0,1=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 1
  | 0,2=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 2
  | 0,3=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 3
  | 0,4=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 4
  | 0,5=>MellinOddKKFifthRadialChargeThreeAllWaves.W J 5
  | 1,0=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 0
  | 1,1=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 1
  | 1,2=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 2
  | 1,3=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 3
  | 1,4=>MellinOddKKFourthRadialChargeFiveAllWaves.W J 4
  | 2,0=>X3 (11/2) J
  | 2,1=>wave1 (11/2) J
  | 2,2=>wave2 (11/2) J
  | 2,3=>W3 J
  | 3,0=>highest (13/2) J
  | 3,1=>middle (13/2) J
  | 3,2=>lowest J
  | 4,0=>X (15/2) J
  | 4,1=>Y J
  | _,_=>0

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
