import AdS4CFT3.MellinOddKKFourthRadialChargeThreeAllWaves
import AdS4CFT3.MellinOddKKFourthRadialClosedSource
import AdS4CFT3.MellinOddRRAllOddChargeThreeThirdActual
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
/-!
# Actual charge-three fourth inward primary residue data

Fourteen true prior physical ancestors subtract from the five
original bare poles, with their genuine radial shift and spin
shift weight products. All fourth-depth clipped and regular
transfers have independent exact proofs. No primary value is
assumed at q=4.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryData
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
  | 1=>angularDifference (7/2) J
  | 2=>simplified (7/2) J
  | 3=>closed (7/2) J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFourthRadialChargeThreeEdgeWaves.W0 J
  | 0,1=>MellinOddKKFourthRadialChargeThreeInteriorWaves.W1 J
  | 0,2=>MellinOddKKFourthRadialChargeThreeInteriorWaves.W2 J
  | 0,3=>MellinOddKKFourthRadialChargeThreeEdgeWaves.W3 J
  | 0,4=>MellinOddKKFourthRadialChargeThreeEdgeWaves.W4 J
  | 1,0=>X3 (9/2) J
  | 1,1=>wave1 (9/2) J
  | 1,2=>wave2 (9/2) J
  | 1,3=>W3 J
  | 2,0=>highest (11/2) J
  | 2,1=>middle (11/2) J
  | 2,2=>lowest J
  | 3,0=>X (13/2) J
  | 3,1=>Y J
  | _,_=>0

def raw (J:ℚ):ℚ:=radialProduct (7/2) J 4*reducedFour (7/2) J

def ancestor (J:ℚ) (i k:ℕ):ℚ:=
    spinProduct (7/2) J k*older (J+2*k) i*wave (J+2*k) i k

def residue (J:ℚ):ℚ:=raw J-∑i∈range 4,∑k∈range (4-i+1),ancestor J i k

def gainPoly (J:ℚ):ℚ:=256*J^8+14336*J^7+333056*J^6+4153856*J^5+30104144*J^4+
  128510144*J^3+313180024*J^2+395710224*J+196777305

def gain (J:ℚ):ℚ:=16*gainPoly J/(9*(J+2)*(J+3)*(J+4)*(J+5)*(2*J+19)*(2*J+21)*(2*J+23)*(2*J+25))

def headRatio (J:ℚ):ℚ:=225*(J+2)*(J+3)*(2*J+11)*(2*J+13)/
  (9371648*(J+6)*(J+7)*(2*J+3)*(2*J+5))

end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryData
