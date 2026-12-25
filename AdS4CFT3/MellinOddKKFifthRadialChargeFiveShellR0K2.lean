import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellCommon
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveReadR0K2
/-!
# Actual absolute shell r=0, k=2 at p=5, depth 5

Connect the exact original angular inverse and physical shell
normalizations. A factored polynomial cancellation occurs on
the entire regular spin domain.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR0K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
open MellinOddKKFifthRadialChargeFiveShellCommon
noncomputable section

def rawNum (J:ℚ):ℚ:=envNum J*radialNum J 0*scaleNum J 0*scalarNum J 6*MellinOddKKFifthRadialChargeFiveReadR0K2.num J
def rawDen (J:ℚ):ℚ:=envDen J*radialDen J 0*scaleDen 0*scalarDen J 6*MellinOddKKFifthRadialChargeFiveReadR0K2.den J

def valueNum (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)^2*(2*J + 11)*(2*J + 13)
def valueDen (J:ℚ):ℚ:=3244032*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 17)*(2*J + 19)*(2*J + 21)
def cancel (J:ℚ):ℚ:=75*J*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J - 1)^2*(2*J + 1)^2*(2*J + 3)^2*(2*J + 5)^3*(2*J + 7)^3*(2*J + 9)^2*(2*J + 11)*(2*J + 13)*(2*J + 23)*(2*J + 25)/1408
def value (J:ℚ):ℚ:=valueNum J/valueDen J

theorem raw_exact (u:ℕ) (H:5≤u):
    clipped (9/2) (2*u) 5*radialFactor (9/2) (2*u) 5 0*scaleFactor (9/2) (2*u) 0*
      readout ((9/2:ℚ)+0) (2*u-2*0) (5-0) (2*(u-2))=
      rawNum (2*u:ℕ)/rawDen (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  have E:=MellinOddKKFifthRadialChargeFiveInverseData.read_exact u 0 2 H (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at E ⊢
  rw [env_exact _ G,radial_exact,scale_exact _ _ (by omega),E]
  unfold MellinOddKKFifthRadialChargeFiveInverseData.read MellinOddKKRegularAngularInverse.read
  dsimp only
  change _*((poch (9/2+(2*u:ℕ)-5) 6^2/
    (((6:ℕ).factorial:ℚ)*poch (2*(9/2+(2*u:ℕ)-5)) (2*6-1)))*
    ∑x∈range (6+1),MellinOddKKFifthRadialChargeFiveInverseData.shortTerm (2*u:ℕ) 0 6 x)=_
  rw [MellinOddKKFifthRadialChargeFiveReadR0K2.summed J0]
  unfold rawNum rawDen scalarNum scalarDen
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem reduced {J:ℚ} (H:10≤J):rawNum J/rawDen J=value J:=by
  have E:rawNum J=valueNum J*cancel J:=by
    unfold rawNum valueNum cancel envNum radialNum scaleNum scalarNum MellinOddKKFifthRadialChargeFiveReadR0K2.num
    norm_num [poch,prod_range_succ] <;> ring
  have D:rawDen J=valueDen J*cancel J:=by
    unfold rawDen valueDen cancel envDen radialDen scaleDen scalarDen MellinOddKKFifthRadialChargeFiveReadR0K2.den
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
    have D2:0<2*J-2:=by linarith
    have D4:0<2*J-4:=by linarith
    have D6:0<2*J-6:=by linarith
    have D7:0<2*J-7:=by linarith
    have D8:0<2*J-8:=by linarith
    have D9:0<2*J-9:=by linarith
    positivity
  rw [E,D,mul_div_mul_right _ _ C,value]

theorem exact (u:ℕ) (H:5≤u):
    clipped (9/2) (2*u) 5*radialFactor (9/2) (2*u) 5 0*scaleFactor (9/2) (2*u) 0*
      readout ((9/2:ℚ)+0) (2*u-2*0) (5-0) (2*(u-2))=value (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  rw [raw_exact u H,reduced (by exact_mod_cast G)]

#print axioms exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR0K2
