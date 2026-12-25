import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
/-!
# Original absolute envelope and shell factors at p=7, depth 4

The actual angular inverse is multiplied by the true Ward
normalization, radial coefficient and four-leg physical factor.
This is the exact finite Pochhammer attachment at the new charge
and depth, including every original sign.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellCommon
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def envNum (J:ℚ):ℚ:=4^4*poch (11/2) 4^2*poch (J+(2:ℚ)) 4
def envDen (J:ℚ):ℚ:=24*poch (J+(21/2:ℚ)) 4*poch (J+(3/2:ℚ)) 4

theorem env_exact (J:ℕ) (H:8≤J):clipped (11/2) J 4=envNum J/envDen J:=by
  unfold clipped
  rw [if_pos (by omega)]
  unfold MellinOddKKGeneralRadialEnvelopeFactor.closed envNum envDen
  dsimp only
  rw [Nat.cast_sub H]
  norm_num only [Nat.cast_ofNat,Nat.factorial]
  rw [show (19/2:ℚ)+((J:ℚ)-8)+1/2=J+(2:ℚ) by ring,
      show (11:ℚ)+J-1/2=J+(21/2:ℚ) by ring,
      show (19/2:ℚ)+((J:ℚ)-8)=J+(3/2:ℚ) by ring]

def radialNum (J:ℚ) (r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (3/2-2*(11/2)-J-4) r*poch (-(4:ℚ)) r
def radialDen (J:ℚ) (r:ℕ):ℚ:=poch (1/2+J-r) r*r.factorial

theorem radial_exact (J r:ℕ):radialFactor (11/2) J 4 r=radialNum J r/radialDen J r:=by
  unfold radialFactor radialNum radialDen
  norm_num only [Nat.cast_ofNat]

def scaleNum (J:ℚ) (r:ℕ):ℚ:=(∏i∈range (2*r),(J-(i:ℚ)))*poch (5:ℚ) r
def scaleDen (r:ℕ):ℚ:=4^r*poch (11/2) r^3

theorem scale_exact (J r:ℕ) (H:2*r≤J):scaleFactor (11/2) J r=scaleNum J r/scaleDen r:=by
  unfold scaleFactor scaleNum scaleDen
  rw [desc_cast H,show (11/2:ℚ)-1/2=5 by norm_num]

def scalarNum (J:ℚ) (N:ℕ):ℚ:=poch (11/2+J-4) N^2
def scalarDen (J:ℚ) (N:ℕ):ℚ:=(N.factorial:ℚ)*poch (2*(11/2+J-4)) (2*N-1)

#print axioms env_exact
#print axioms scale_exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellCommon
