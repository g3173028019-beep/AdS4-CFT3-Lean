import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
/-!
# Original common envelope and radial/scale factors at p3, depth four

Keep the independently derived short inverse sum separate from
the original absolute envelope, radial coefficients and four-leg
normalization. All factors are exact physical definitions; only
their finite Pochhammer products remain.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section

def envNum (J:ℚ):ℚ:=4^4*poch (7/2) 4^2*poch J 4
def envDen (J:ℚ):ℚ:=24*poch (J+13/2) 4*poch (J-1/2) 4

theorem env_exact (J:ℕ) (H:8≤J):clipped (7/2) J 4=envNum J/envDen J:=by
  unfold clipped
  rw [if_pos (by omega)]
  unfold MellinOddKKGeneralRadialEnvelopeFactor.closed envNum envDen
  dsimp only
  rw [Nat.cast_sub H]
  norm_num only [Nat.cast_ofNat, Nat.factorial]
  rw [show (15/2:ℚ)+((J:ℚ)-8)+1/2=J by ring,
    show (7:ℚ)+J-1/2=J+13/2 by ring,
    show (15/2:ℚ)+((J:ℚ)-8)=J-1/2 by ring]

def radialNum (J:ℚ) (r:ℕ):ℚ:=
  (-1:ℚ)^r*poch (3/2-2*(7/2)-J-4) r*poch (-(4:ℚ)) r
def radialDen (J:ℚ) (r:ℕ):ℚ:=poch (1/2+J-r) r*r.factorial

theorem radial_exact (J r:ℕ):radialFactor (7/2) J 4 r=radialNum J r/radialDen J r:=by
  unfold radialFactor radialNum radialDen
  norm_num only [Nat.cast_ofNat]

def scaleNum (J:ℚ) (r:ℕ):ℚ:=(∏i∈range (2*r),(J-(i:ℚ)))*poch (3:ℚ) r
def scaleDen (r:ℕ):ℚ:=4^r*poch (7/2) r^3

theorem desc_cast {J k:ℕ} (H:k≤J):
    (J.descFactorial k:ℚ)=∏i∈range k,((J:ℚ)-i):=by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro i hi
  exact Nat.cast_sub (by have:=mem_range.mp hi;omega)

theorem scale_exact (J r:ℕ) (H:2*r≤J):scaleFactor (7/2) J r=scaleNum J r/scaleDen r:=by
  unfold scaleFactor scaleNum scaleDen
  rw [desc_cast H,show (7/2:ℚ)-1/2=3 by norm_num]

def scalarNum (J:ℚ) (N:ℕ):ℚ:=poch (7/2+J-4) N^2
def scalarDen (J:ℚ) (N:ℕ):ℚ:=(N.factorial:ℚ)*poch (2*(7/2+J-4)) (2*N-1)

#print axioms env_exact
#print axioms scale_exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
