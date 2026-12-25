import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR0K1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR1K1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR0K2
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR1K2
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveShellR2K2
/-!
# Actual interior waves at physical charge 5, original depth 5

Each regular intermediate even-spin wave is an exact sum of
the independently verified original radial shells with true
marked column and absolute normalization. Clipped spins use
distinct direct physical traces.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInteriorWaves
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:=-J*(J - 1)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(36*J^2 + 396*J + 881)/((J + 4)*(J + 5)^2*(J + 6)^2*(J + 7)*(2*J - 1)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(2*J + 23)*(113246208*J + 339738624))

theorem sum1 {J:ℚ} (H:10≤J):
    MellinOddKKFifthRadialChargeFiveShellR0K1.value J+
    MellinOddKKFifthRadialChargeFiveShellR1K1.value J=W1 J:=by
  unfold MellinOddKKFifthRadialChargeFiveShellR0K1.value MellinOddKKFifthRadialChargeFiveShellR0K1.valueNum MellinOddKKFifthRadialChargeFiveShellR0K1.valueDen
    MellinOddKKFifthRadialChargeFiveShellR1K1.value MellinOddKKFifthRadialChargeFiveShellR1K1.valueNum MellinOddKKFifthRadialChargeFiveShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:5≤u):direct (9/2) (2*u) 5 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFifthRadialChargeFiveShellR0K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFifthRadialChargeFiveShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  rw [E0,E1,sum1 J0]

#print axioms direct1
def W2 (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 9)^2*(528*J^4 + 9504*J^3 + 60104*J^2 + 156024*J + 139981)/((J + 3)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J - 3)*(2*J - 1)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(3244032*J + 6488064))

theorem sum2 {J:ℚ} (H:10≤J):
    MellinOddKKFifthRadialChargeFiveShellR0K2.value J+
    MellinOddKKFifthRadialChargeFiveShellR1K2.value J+
    MellinOddKKFifthRadialChargeFiveShellR2K2.value J=W2 J:=by
  unfold MellinOddKKFifthRadialChargeFiveShellR0K2.value MellinOddKKFifthRadialChargeFiveShellR0K2.valueNum MellinOddKKFifthRadialChargeFiveShellR0K2.valueDen
    MellinOddKKFifthRadialChargeFiveShellR1K2.value MellinOddKKFifthRadialChargeFiveShellR1K2.valueNum MellinOddKKFifthRadialChargeFiveShellR1K2.valueDen
    MellinOddKKFifthRadialChargeFiveShellR2K2.value MellinOddKKFifthRadialChargeFiveShellR2K2.valueNum MellinOddKKFifthRadialChargeFiveShellR2K2.valueDen W2
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct2 (u:ℕ) (H:5≤u):direct (9/2) (2*u) 5 (2*(u-2))=W2 (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-2))/2=2 by omega,min_eq_right (by decide:2≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFifthRadialChargeFiveShellR0K2.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFifthRadialChargeFiveShellR1K2.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  have E2:=MellinOddKKFifthRadialChargeFiveShellR2K2.exact u H
  norm_num only [Nat.cast_ofNat] at E2
  rw [E0,E1,E2,sum2 J0]

#print axioms direct2
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInteriorWaves
