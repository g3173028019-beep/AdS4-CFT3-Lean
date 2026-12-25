import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellCommon
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeReadR2K2
/-!
# Actual absolute shell r=2, k=2 at p=3, depth 5

Connect the exact original angular inverse and physical shell
normalizations. A factored polynomial cancellation occurs on
the entire regular spin domain.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR2K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKFifthRadialChargeThreeShellCommon
noncomputable section

def rawNum (J:ℚ):ℚ:=envNum J*radialNum J 2*scaleNum J 2*scalarNum J 6*MellinOddKKFifthRadialChargeThreeReadR2K2.num J
def rawDen (J:ℚ):ℚ:=envDen J*radialDen J 2*scaleDen 2*scalarDen J 6*MellinOddKKFifthRadialChargeThreeReadR2K2.den J

def valueNum (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 3)*(2*J + 5)*(2*J + 7)^2
def valueDen (J:ℚ):ℚ:=32256*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J - 3)*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)
def cancel (J:ℚ):ℚ:=2679075*J*(J - 1)*(J + 1)*(J + 2)*(J + 3)*(2*J - 3)^2*(2*J - 1)^2*(2*J + 1)^2*(2*J + 3)^3*(2*J + 5)^3*(2*J + 7)^2*(2*J + 19)*(2*J + 21)/64
def value (J:ℚ):ℚ:=valueNum J/valueDen J

theorem raw_exact (u:ℕ) (H:5≤u):
    clipped (7/2) (2*u) 5*radialFactor (7/2) (2*u) 5 2*scaleFactor (7/2) (2*u) 2*
      readout ((7/2:ℚ)+2) (2*u-2*2) (5-2) (2*(u-2))=
      rawNum (2*u:ℕ)/rawDen (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  have E:=MellinOddKKFifthRadialChargeThreeInverseData.read_exact u 2 2 H (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at E ⊢
  rw [env_exact _ G,radial_exact,scale_exact _ _ (by omega),E]
  unfold MellinOddKKFifthRadialChargeThreeInverseData.read MellinOddKKRegularAngularInverse.read
  dsimp only
  change _*((poch (7/2+(2*u:ℕ)-5) 6^2/
    (((6:ℕ).factorial:ℚ)*poch (2*(7/2+(2*u:ℕ)-5)) (2*6-1)))*
    ∑x∈range (6+1),MellinOddKKFifthRadialChargeThreeInverseData.shortTerm (2*u:ℕ) 2 6 x)=_
  rw [MellinOddKKFifthRadialChargeThreeReadR2K2.summed J0]
  unfold rawNum rawDen scalarNum scalarDen
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reduced {J:ℚ} (H:10≤J):rawNum J/rawDen J=value J:=by
  have E:rawNum J=valueNum J*cancel J:=by
    unfold rawNum valueNum cancel envNum radialNum scaleNum scalarNum MellinOddKKFifthRadialChargeThreeReadR2K2.num
    norm_num [poch,prod_range_succ]
    ring
  have D:rawDen J=valueDen J*cancel J:=by
    unfold rawDen valueDen cancel envDen radialDen scaleDen scalarDen MellinOddKKFifthRadialChargeThreeReadR2K2.den
    norm_num [poch,Nat.factorial]
    ring
  have C:cancel J≠0:=by
    unfold cancel
    have J0:0≤J:=by linarith
    have T:0<J-1:=by linarith
    have T2:0<2*J-1:=by linarith
    have T3:0<2*J-3:=by linarith
    have T4:0<2*J-5:=by linarith
    positivity
  rw [E,D,mul_div_mul_right _ _ C,value]

theorem exact (u:ℕ) (H:5≤u):
    clipped (7/2) (2*u) 5*radialFactor (7/2) (2*u) 5 2*scaleFactor (7/2) (2*u) 2*
      readout ((7/2:ℚ)+2) (2*u-2*2) (5-2) (2*(u-2))=value (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  rw [raw_exact u H,reduced (by exact_mod_cast G)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR2K2
