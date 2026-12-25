import AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellR0K1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenShellR1K1
/-!
# Actual interior waves at physical charge 7, original depth 4

Each regular intermediate even-spin wave is an exact sum of
the independently verified original radial shells with true
marked column and absolute normalization. Clipped spins use
distinct direct physical traces.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenInteriorWaves
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:=-J*(J - 1)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 11)^2*(2*J + 13)^2*(44*J^2 + 528*J + 1425)/((J + 5)*(J + 6)^2*(J + 7)*(J + 8)*(2*J - 1)*(2*J + 21)*(2*J + 23)*(2*J + 25)*(1081344*J + 4325376))

theorem sum1 {J:ℚ} (H:8≤J):
    MellinOddKKFourthRadialChargeSevenShellR0K1.value J+
    MellinOddKKFourthRadialChargeSevenShellR1K1.value J=W1 J:=by
  unfold MellinOddKKFourthRadialChargeSevenShellR0K1.value MellinOddKKFourthRadialChargeSevenShellR0K1.valueNum MellinOddKKFourthRadialChargeSevenShellR0K1.valueDen
    MellinOddKKFourthRadialChargeSevenShellR1K1.value MellinOddKKFourthRadialChargeSevenShellR1K1.valueNum MellinOddKKFourthRadialChargeSevenShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:4≤u):direct (11/2) (2*u) 4 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤4),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFourthRadialChargeSevenShellR0K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFourthRadialChargeSevenShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  rw [E0,E1,sum1 J0]

#print axioms direct1
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenInteriorWaves
