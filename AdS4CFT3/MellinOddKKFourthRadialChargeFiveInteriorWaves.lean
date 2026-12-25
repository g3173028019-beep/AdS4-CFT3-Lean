import AdS4CFT3.MellinOddKKFourthRadialChargeFiveShellR0K1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveShellR1K1
/-!
# Actual interior waves at physical charge 5, original depth 4

Each regular intermediate even-spin wave is an exact sum of
the independently verified original radial shells with true
marked column and absolute normalization. Clipped spins use
distinct direct physical traces.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveInteriorWaves
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:=-J*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)^2*(2*J + 11)^2*(12*J^2 + 120*J + 257)/((J + 4)*(J + 5)^2*(J + 6)*(J + 7)*(2*J - 1)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(294912*J + 884736))

theorem sum1 {J:ℚ} (H:8≤J):
    MellinOddKKFourthRadialChargeFiveShellR0K1.value J+
    MellinOddKKFourthRadialChargeFiveShellR1K1.value J=W1 J:=by
  unfold MellinOddKKFourthRadialChargeFiveShellR0K1.value MellinOddKKFourthRadialChargeFiveShellR0K1.valueNum MellinOddKKFourthRadialChargeFiveShellR0K1.valueDen
    MellinOddKKFourthRadialChargeFiveShellR1K1.value MellinOddKKFourthRadialChargeFiveShellR1K1.valueNum MellinOddKKFourthRadialChargeFiveShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:4≤u):direct (9/2) (2*u) 4 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤4),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFourthRadialChargeFiveShellR0K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFourthRadialChargeFiveShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  rw [E0,E1,sum1 J0]

#print axioms direct1
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveInteriorWaves
