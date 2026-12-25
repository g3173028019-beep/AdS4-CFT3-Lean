import AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellCommon
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenReadR0K1
/-!
# Actual absolute shell r=0, k=1 at p=7, depth 4

Connect the exact original angular inverse and physical shell
normalizations. A factored polynomial cancellation occurs on
the entire regular spin domain.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellR0K1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKFourthRadialChargeSevenShellCommon
noncomputable section

def rawNum (J:ℚ):ℚ:=envNum J*radialNum J 0*scaleNum J 0*scalarNum J 6*MellinOddKKFourthRadialChargeSevenReadR0K1.num J
def rawDen (J:ℚ):ℚ:=envDen J*radialDen J 0*scaleDen 0*scalarDen J 6*MellinOddKKFourthRadialChargeSevenReadR0K1.den J

def valueNum (J:ℚ):ℚ:=-J*(J - 1)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)
def valueDen (J:ℚ):ℚ:=1081344*(J + 4)*(J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(2*J + 21)*(2*J + 23)*(2*J + 25)
def cancel (J:ℚ):ℚ:=45*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(2*J + 3)^2*(2*J + 5)^2*(2*J + 7)^2*(2*J + 9)^3*(2*J + 11)^2*(2*J + 13)^2*(2*J + 15)*(2*J + 27)/704
def value (J:ℚ):ℚ:=valueNum J/valueDen J

theorem raw_exact (u:ℕ) (H:4≤u):
    clipped (11/2) (2*u) 4*radialFactor (11/2) (2*u) 4 0*scaleFactor (11/2) (2*u) 0*
      readout ((11/2:ℚ)+0) (2*u-2*0) (4-0) (2*(u-1))=
      rawNum (2*u:ℕ)/rawDen (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  have E:=MellinOddKKFourthRadialChargeSevenInverseData.read_exact u 0 1 H (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at E ⊢
  rw [env_exact _ G,radial_exact,scale_exact _ _ (by omega),E]
  unfold MellinOddKKFourthRadialChargeSevenInverseData.read MellinOddKKRegularAngularInverse.read
  dsimp only
  change _*((poch (11/2+(2*u:ℕ)-4) 6^2/
    (((6:ℕ).factorial:ℚ)*poch (2*(11/2+(2*u:ℕ)-4)) (2*6-1)))*
    ∑x∈range (6+1),MellinOddKKFourthRadialChargeSevenInverseData.shortTerm (2*u:ℕ) 0 6 x)=_
  rw [MellinOddKKFourthRadialChargeSevenReadR0K1.summed J0]
  unfold rawNum rawDen scalarNum scalarDen
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reduced {J:ℚ} (H:8≤J):rawNum J/rawDen J=value J:=by
  have E:rawNum J=valueNum J*cancel J:=by
    unfold rawNum valueNum cancel envNum radialNum scaleNum scalarNum MellinOddKKFourthRadialChargeSevenReadR0K1.num
    norm_num [poch,prod_range_succ] <;> ring
  have D:rawDen J=valueDen J*cancel J:=by
    unfold rawDen valueDen cancel envDen radialDen scaleDen scalarDen MellinOddKKFourthRadialChargeSevenReadR0K1.den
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
    have D2:0<2*J-2:=by linarith
    have D4:0<2*J-4:=by linarith
    have D6:0<2*J-6:=by linarith
    have D7:0<2*J-7:=by linarith
    positivity
  rw [E,D,mul_div_mul_right _ _ C,value]

theorem exact (u:ℕ) (H:4≤u):
    clipped (11/2) (2*u) 4*radialFactor (11/2) (2*u) 4 0*scaleFactor (11/2) (2*u) 0*
      readout ((11/2:ℚ)+0) (2*u-2*0) (4-0) (2*(u-1))=value (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  rw [raw_exact u H,reduced (by exact_mod_cast G)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellR0K1
