import AdS4CFT3.MellinOddKKSixthRadialChargeThreeAllWaves
import AdS4CFT3.MellinOddKKSixthRadialClosedSource
import AdS4CFT3.MellinOddRRAllOddChargeThreeThirdActual
import AdS4CFT3.MellinOddKKRelativeWeightShiftProducts
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryGain
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
/-!
# Actual charge-3, inward-6 original physical tree data

All earlier actual physical heads and normalized transfers are
retained. The new leading-depth wave family is computed from
the actual marked angular shell; all lower depth waves share
their exact predecessor absolute parameter A. The final primary
ratio is independently obtained from the true raw source minus
the actual earlier descendants and the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed)
open MellinOddKKSixthRadialClosedSource (reducedSix)
noncomputable section

def older (J:ℚ):ℕ→ℚ
  | 0=>1
  | 1=>angularDifference (7/2) J
  | 2=>simplified (7/2) J
  | 3=>closed (7/2) J
  | 4=>MellinOddKKFourthRadialChargeThreePrimaryData.gain J*MellinOddKKFourthRadialChargeThreePrimaryData.headRatio J
  | 5=>MellinOddKKFifthRadialChargeThreePrimaryData.gain J*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio J
  | _=>0

def wave (J:ℚ):ℕ→ℕ→ℚ
  | 0,k=>MellinOddKKSixthRadialChargeThreeAllWaves.W J k
  | i+1,k=>MellinOddKKFifthRadialChargeFivePrimaryData.wave J i k

def raw (J:ℚ):ℚ:=radialProduct (7/2) J 6*reducedSix (7/2) J
def ancestor (J:ℚ) (i k:ℕ):ℚ:=
  spinProduct (7/2) J k*older (J+2*k) i*wave (J+2*k) i k
def residue (J:ℚ):ℚ:=raw J-∑i∈range 6,∑k∈range (6-i+1),ancestor J i k

def gain (J:ℚ):ℚ:=(655360*J^12 + 70778880*J^11 + 3391160320*J^10 + 94991155200*J^9 + 1726125383680*J^8 + 21349142691840*J^7 + 183488743055360*J^6 + 1099170315878400*J^5 + 4533264808040960*J^4 + 12489438581729280*J^3 + 21690596922648320*J^2 + 21164431353638400*J + 8686806305688000)/((J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 23)*(2*J + 25)*(2*J + 27)*(2*J + 29)*(2*J + 31)*(2*J + 33)*(143*J + 286))
def headRatio (J:ℚ):ℚ:=7*(J + 2)*(J + 3)*(2*J + 15)*(2*J + 17)/(71303168*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5))
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
