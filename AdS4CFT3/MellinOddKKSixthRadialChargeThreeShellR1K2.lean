import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellCommon
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeReadR1K2
/-!
# Actual absolute shell r=1, k=2 at p=3, depth 6

Connect the exact original angular inverse and physical shell
normalizations. A factored polynomial cancellation occurs on
the entire regular spin domain.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR1K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKSixthRadialChargeThreeShellCommon
noncomputable section

def rawNum (J:ℚ):ℚ:=envNum J*radialNum J 1*scaleNum J 1*scalarNum J 8*MellinOddKKSixthRadialChargeThreeReadR1K2.num J
def rawDen (J:ℚ):ℚ:=envDen J*radialDen J 1*scaleDen 1*scalarDen J 8*MellinOddKKSixthRadialChargeThreeReadR1K2.den J

def valueNum (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 5)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)
def valueDen (J:ℚ):ℚ:=33030144*(J + 1)*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)
def cancel (J:ℚ):ℚ:=77175*J*(J - 2)*(J - 1)*(J + 1)*(J + 2)*(J + 3)*(J + 6)*(2*J - 5)^2*(2*J - 3)^2*(2*J - 1)^2*(2*J + 1)^2*(2*J + 3)^3*(2*J + 5)^3*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)*(2*J + 21)*(2*J + 23)/512
def value (J:ℚ):ℚ:=valueNum J/valueDen J

theorem raw_exact (u:ℕ) (H:6≤u):
    clipped (7/2) (2*u) 6*radialFactor (7/2) (2*u) 6 1*scaleFactor (7/2) (2*u) 1*
      readout ((7/2:ℚ)+1) (2*u-2*1) (6-1) (2*(u-2))=
      rawNum (2*u:ℕ)/rawDen (2*u:ℕ):=by
  have G:12≤2*u:=by omega
  have J0:(12:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  have E:=MellinOddKKSixthRadialChargeThreeInverseData.read_exact u 1 2 H (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at E ⊢
  rw [env_exact _ G,radial_exact,scale_exact _ _ (by omega),E]
  unfold MellinOddKKSixthRadialChargeThreeInverseData.read MellinOddKKRegularAngularInverse.read
  dsimp only
  change _*((poch (7/2+(2*u:ℕ)-6) 8^2/
    (((8:ℕ).factorial:ℚ)*poch (2*(7/2+(2*u:ℕ)-6)) (2*8-1)))*
    ∑x∈range (8+1),MellinOddKKSixthRadialChargeThreeInverseData.shortTerm (2*u:ℕ) 1 8 x)=_
  rw [MellinOddKKSixthRadialChargeThreeReadR1K2.summed J0]
  unfold rawNum rawDen scalarNum scalarDen
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reduced {J:ℚ} (H:12≤J):rawNum J/rawDen J=value J:=by
  have E:rawNum J=valueNum J*cancel J:=by
    unfold rawNum valueNum cancel envNum radialNum scaleNum scalarNum MellinOddKKSixthRadialChargeThreeReadR1K2.num
    norm_num [poch,prod_range_succ] <;> ring
  have D:rawDen J=valueDen J*cancel J:=by
    unfold rawDen valueDen cancel envDen radialDen scaleDen scalarDen MellinOddKKSixthRadialChargeThreeReadR1K2.den
    norm_num [poch,Nat.factorial] <;> ring
  have C:cancel J≠0:=by
    unfold cancel
    have J0:0≤J:=by linarith
    have T:0<J-1:=by linarith
    have T2:0<2*J-1:=by linarith
    have T3:0<2*J-3:=by linarith
    have T4:0<2*J-5:=by linarith
    have C2:0<J-2:=by linarith
    have C3:0<J-3:=by linarith
    have C4:0<J-4:=by linarith
    have C5:0<J-5:=by linarith
    have C6:0<J-6:=by linarith
    have C7:0<J-7:=by linarith
    have C8:0<J-8:=by linarith
    have C9:0<J-9:=by linarith
    have C10:0<J-10:=by linarith
    have C11:0<J-11:=by linarith
    have D2:0<2*J-2:=by linarith
    have D4:0<2*J-4:=by linarith
    have D6:0<2*J-6:=by linarith
    have D7:0<2*J-7:=by linarith
    have D8:0<2*J-8:=by linarith
    have D9:0<2*J-9:=by linarith
    have D10:0<2*J-10:=by linarith
    have D11:0<2*J-11:=by linarith
    positivity
  rw [E,D,mul_div_mul_right _ _ C,value]

theorem exact (u:ℕ) (H:6≤u):
    clipped (7/2) (2*u) 6*radialFactor (7/2) (2*u) 6 1*scaleFactor (7/2) (2*u) 1*
      readout ((7/2:ℚ)+1) (2*u-2*1) (6-1) (2*(u-2))=value (2*u:ℕ):=by
  have G:12≤2*u:=by omega
  rw [raw_exact u H,reduced (by exact_mod_cast G)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR1K2
