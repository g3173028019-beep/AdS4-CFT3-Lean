import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR0K1
/-!
# True fourth-depth charge-three intermediate shell r=0, k=1

The independent exact finite inverse is multiplied by the
original absolute envelope, radial and four-leg factors.
The physically required numerator and denominator share an
explicit nonzero product; no long-spin normalization is
evaluated numerically.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR0K1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKFourthRadialChargeThreeShellCommon
noncomputable section

def rawNum (J:ℚ):ℚ:=envNum J*radialNum J 0*scaleNum J 0*scalarNum J 6*MellinOddKKFourthRadialChargeThreeReadR0K1.num J
def rawDen (J:ℚ):ℚ:=envDen J*radialDen J 0*scaleDen 0*scalarDen J 6*MellinOddKKFourthRadialChargeThreeReadR0K1.den J

def valueNum (J:ℚ):ℚ:=-J*(J - 1)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)
def valueDen (J:ℚ):ℚ:=688128*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def cancel (J:ℚ):ℚ:=45*J*(J + 1)*(J + 2)*(J + 3)*(J + 6)*(2*J - 1)^2*(2*J + 1)^2*(2*J + 3)^2*(2*J + 5)^3*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)*(2*J + 19)/448
def value (J:ℚ):ℚ:=valueNum J/valueDen J

theorem raw_exact (u:ℕ) (H:4≤u):
    clipped (7/2) (2*u) 4*radialFactor (7/2) (2*u) 4 0*scaleFactor (7/2) (2*u) 0*
      readout ((7/2:ℚ)+0) (2*u-2*0) (4-0) (2*(u-1))=
      rawNum (2*u:ℕ)/rawDen (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  have E:=MellinOddKKFourthRadialChargeThreeInverseData.read_exact u 0 1 H (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at E ⊢
  rw [env_exact _ G,radial_exact,scale_exact _ _ (by omega),E]
  unfold MellinOddKKFourthRadialChargeThreeInverseData.read
  dsimp only
  rw [MellinOddKKFourthRadialChargeThreeReadR0K1.summed J0]
  unfold rawNum rawDen scalarNum scalarDen
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reduced {J:ℚ} (H:8≤J):rawNum J/rawDen J=value J:=by
  have E:rawNum J=valueNum J*cancel J:=by
    unfold rawNum valueNum cancel envNum radialNum scaleNum scalarNum MellinOddKKFourthRadialChargeThreeReadR0K1.num
    norm_num [poch,prod_range_succ]
    ring
  have D:rawDen J=valueDen J*cancel J:=by
    unfold rawDen valueDen cancel envDen radialDen scaleDen scalarDen MellinOddKKFourthRadialChargeThreeReadR0K1.den
    norm_num [poch,Nat.factorial]
    ring
  have C:cancel J≠0:=by
    unfold cancel
    have J0:0≤J:=by linarith
    have T:0<J-1:=by linarith
    have T2:0<2*J-1:=by linarith
    positivity
  rw [E,D,mul_div_mul_right _ _ C,value]

theorem exact (u:ℕ) (H:4≤u):
    clipped (7/2) (2*u) 4*radialFactor (7/2) (2*u) 4 0*scaleFactor (7/2) (2*u) 0*
      readout ((7/2:ℚ)+0) (2*u-2*0) (4-0) (2*(u-1))=value (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  rw [raw_exact u H,reduced (by exact_mod_cast G)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR0K1
