import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
/-!
# Original absolute envelope and shell factors at p=3, depth 6

The actual angular inverse is multiplied by the true Ward
normalization, radial coefficient and four-leg physical factor.
This is the exact finite Pochhammer attachment at the new charge
and depth, including every original sign.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellCommon
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def envNum (J:ℚ):ℚ:=4^6*poch (7/2) 6^2*poch (J+(-2:ℚ)) 6
def envDen (J:ℚ):ℚ:=720*poch (J+(13/2:ℚ)) 6*poch (J+(-5/2:ℚ)) 6

theorem env_exact (J:ℕ) (H:12≤J):clipped (7/2) J 6=envNum J/envDen J:=by
  unfold clipped
  rw [if_pos (by omega)]
  unfold MellinOddKKGeneralRadialEnvelopeFactor.closed envNum envDen
  dsimp only
  rw [Nat.cast_sub H]
  norm_num only [Nat.cast_ofNat,Nat.factorial]
  rw [show (19/2:ℚ)+((J:ℚ)-12)+1/2=J+(-2:ℚ) by ring,
      show (7:ℚ)+J-1/2=J+(13/2:ℚ) by ring,
      show (19/2:ℚ)+((J:ℚ)-12)=J+(-5/2:ℚ) by ring]
  rw [show (-5/2:ℚ)=-(5/2) by norm_num]

def radialNum (J:ℚ) (r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (3/2-2*(7/2)-J-6) r*poch (-(6:ℚ)) r
def radialDen (J:ℚ) (r:ℕ):ℚ:=poch (1/2+J-r) r*r.factorial

theorem radial_exact (J r:ℕ):radialFactor (7/2) J 6 r=radialNum J r/radialDen J r:=by
  unfold radialFactor radialNum radialDen
  norm_num only [Nat.cast_ofNat]

def scaleNum (J:ℚ) (r:ℕ):ℚ:=(∏i∈range (2*r),(J-(i:ℚ)))*poch (3:ℚ) r
def scaleDen (r:ℕ):ℚ:=4^r*poch (7/2) r^3

theorem scale_exact (J r:ℕ) (H:2*r≤J):scaleFactor (7/2) J r=scaleNum J r/scaleDen r:=by
  unfold scaleFactor scaleNum scaleDen
  rw [desc_cast H,show (7/2:ℚ)-1/2=3 by norm_num]

def scalarNum (J:ℚ) (N:ℕ):ℚ:=poch (7/2+J-6) N^2
def scalarDen (J:ℚ) (N:ℕ):ℚ:=(N.factorial:ℚ)*poch (2*(7/2+J-6)) (2*N-1)

#print axioms env_exact
#print axioms scale_exact
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellCommon
