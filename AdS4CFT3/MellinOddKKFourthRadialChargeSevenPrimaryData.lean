import AdS4CFT3.MellinOddKKFourthRadialChargeSevenAllWaves
import AdS4CFT3.MellinOddKKFourthRadialClosedSource
import AdS4CFT3.MellinOddRRAllOddChargeSevenThirdTree
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
import AdS4CFT3.MellinOddKKLowDepthPhysicalWaveTable
/-!
# Actual charge-7, inward-4 original physical tree data

All earlier actual physical heads and normalized transfers are
retained. The new leading-depth wave family is computed from
the actual marked angular shell; all lower depth waves share
their exact predecessor absolute parameter A. The final primary
ratio is independently obtained from the true raw source minus
the actual earlier descendants and the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed)
open MellinOddKKFourthRadialClosedSource (reducedFour)
noncomputable section

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>angularDifference (11/2) J
  | 2=>simplified (11/2) J
  | 3=>closed (11/2) J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKFourthRadialChargeSevenAllWaves.W J k
  | i+1,k=>MellinOddKKLowDepthPhysicalWaveTable.W ((11/2:ℚ)+((i+1:ℕ):ℚ)) J (3-i) k

def raw (J:ℚ):ℚ:=radialProduct (11/2) J 4*reducedFour (11/2) J
def ancestor (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct (11/2) J k*older (J+2*k) i*wave (J+2*k) i k
def residue (J:ℚ):ℚ:=raw J-∑i∈range 4,∑k∈range (4-i+1),ancestor J i k

def gain (J:ℚ):ℚ:=(2*J + 13)*(1440*J + 7920)*(640*J^8 + 46080*J^7 + 1355136*J^6 + 20922624*J^5 + 182021808*J^4 + 898077888*J^3 + 2444380856*J^2 + 3358586736*J + 1781631513)/((J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(91*J + 364))
def headRatio (J:ℚ):ℚ:=49*(J + 4)*(J + 5)*(2*J + 15)*(2*J + 17)/(2785280*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 9))
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
