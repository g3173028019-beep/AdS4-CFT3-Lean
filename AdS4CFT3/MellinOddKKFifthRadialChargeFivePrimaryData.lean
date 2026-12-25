import AdS4CFT3.MellinOddKKFifthRadialChargeFiveAllWaves
import AdS4CFT3.MellinOddKKFifthRadialClosedSource
import AdS4CFT3.MellinOddRRAllOddChargeFiveThirdTree
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryGain
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
/-!
# Actual charge-5, inward-5 original physical tree data

All earlier actual physical heads and normalized transfers are
retained. The new leading-depth wave family is computed from
the actual marked angular shell; all lower depth waves share
their exact predecessor absolute parameter A. The final primary
ratio is independently obtained from the true raw source minus
the actual earlier descendants and the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed)
open MellinOddKKFifthRadialClosedSource (reducedFive)
noncomputable section

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>angularDifference (9/2) J
  | 2=>simplified (9/2) J
  | 3=>closed (9/2) J
  | 4=>MellinOddKKFourthRadialChargeFivePrimaryData.gain J*MellinOddKKFourthRadialChargeFivePrimaryData.headRatio J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKFifthRadialChargeFiveAllWaves.W J k
  | i+1,k=>MellinOddKKFourthRadialChargeSevenPrimaryData.wave J i k

def raw (J:ℚ):ℚ:=radialProduct (9/2) J 5*reducedFive (9/2) J
def ancestor (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct (9/2) J k*older (J+2*k) i*wave (J+2*k) i k
def residue (J:ℚ):ℚ:=raw J-∑i∈range 5,∑k∈range (5-i+1),ancestor J i k

def gain (J:ℚ):ℚ:=(384*J + 2496)*(512*J^10 + 46080*J^9 + 1782400*J^8 + 38753280*J^7 + 520443840*J^6 + 4474382976*J^5 + 24749927824*J^4 + 86455738944*J^3 + 181609862822*J^2 + 206014023468*J + 95081327775)/((J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(13*J + 39))
def headRatio (J:ℚ):ℚ:=49*(J + 3)*(J + 4)*(2*J + 15)*(2*J + 17)/(40108032*(J + 8)*(J + 9)*(2*J + 5)*(2*J + 7))
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
