import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactorCombine
import AdS4CFT3.MellinOddKKSecondRadialHeadRatioCore
import AdS4CFT3.MellinOddKKFirstRadialWeightShifts
/-!
# Absolute radial head of the second inward tower

The universal second-inward rational residue is converted back to
the actual primary normalization with the original two-step Ward
head ratio. The factorial-normalized earlier candidate
SecondSpinTransfer.transfer is twice the primary ratio.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialPrimaryHead
open MellinOddKKSecondRadialPrimaryFactor (simplified poly)
open MellinOddKKFirstRadialPublishedFactor (ward headRatio head_reduced)
open MellinOddKKChargeReadout (head₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

/-- The cubic is recorded verbatim from the earlier finite-band
  SecondSpinTransfer, without importing or rechecking its historical
  finite-spin proof closure. It has the factorial-normalized factor 2. -/
def cubic (J p:ℚ):ℚ:=(2*J+3)*(2*J+5)*p^3+
  2*(2*J+5)*(2*J^2+16*J+19)*p^2+
  4*(J^4+20*J^3+122*J^2+273*J+194)*p+
  4*(3*J^4+42*J^3+203*J^2+392*J+252)

def primaryGain (J p:ℚ):ℚ:=
  2*(p-1)*(p+1)*(p+2*J)*(p+2*J+2)*cubic J p/
  ((2*J+3)*(2*J+5)*p*(p+2*J+1)*(p+2*J+3)*(2*p+2*J+9)*(2*p+2*J+11))

theorem ratio02 {p:ℚ} (hp:1<p) (j:ℕ):
    head₀ p 0 j/head₀ p 2 j=256*ward p j/ward (p+4) j:=by
  have E:poch (1/2) j≠0:=(positive (by norm_num) _).ne'
  have B:MellinOddKKChargeReadout.ward₀ p 0≠0:=(MellinOddKKFiniteWardWindow.ward_pos hp 0).ne'
  have W:MellinOddKKChargeReadout.ward₀ (p+4) j≠0:=(MellinOddKKFiniteWardWindow.ward_pos (by linarith) j).ne'
  unfold head₀
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,Nat.mul_zero,Nat.zero_add,add_zero,mul_zero,Nat.mul_one]
  rw [pow_add]
  change _=256*MellinOddKKChargeReadout.ward₀ p j/MellinOddKKChargeReadout.ward₀ (p+4) j
  field_simp [E,B,W] <;> ring

theorem two_head {p J:ℚ} (hp:1<p) (hJ:0≤J):
    ward p J/ward (p+4) J=headRatio p J*headRatio (p+2) J:=by
  have W:ward (p+2) J≠0:=by unfold ward;positivity [show 0<p+2-1 by linarith]
  rw [←head_reduced hp hJ,←head_reduced (by linarith:1<p+2) hJ]
  rw [show p+2+2=p+4 by ring]
  field_simp [W] <;> ring

set_option maxHeartbeats 3000000 in
theorem closed {p J:ℚ} (hp:1<p) (hJ:0≤J):
    simplified ((p+4)/2) J*256*ward p J/ward (p+4) J=
        primaryGain J p:=by
  rw [show simplified ((p+4)/2) J*256*ward p J/ward (p+4) J=
      simplified ((p+4)/2) J*256*(ward p J/ward (p+4) J) by ring,two_head hp hJ]
  unfold simplified poly headRatio primaryGain cubic
  have p0:0<p:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

#print axioms closed
end
end AdS4CFT3.MellinOddKKSecondRadialPrimaryHead
