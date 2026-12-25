import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR0K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR1K1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR0K2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR1K2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeShellR2K2
/-!
# Actual interior waves at physical charge 3, original depth 5

Each regular intermediate even-spin wave is an exact sum of
the independently verified original radial shells with true
marked column and absolute normalization. Clipped spins use
distinct direct physical traces.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeInteriorWaves
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:=-J*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(28*J^2 + 252*J + 407)/((J + 3)*(J + 4)^2*(J + 5)^2*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(88080384*J + 176160768))

theorem sum1 {J:ℚ} (H:10≤J):
    MellinOddKKFifthRadialChargeThreeShellR0K1.value J+
    MellinOddKKFifthRadialChargeThreeShellR1K1.value J=W1 J:=by
  unfold MellinOddKKFifthRadialChargeThreeShellR0K1.value MellinOddKKFifthRadialChargeThreeShellR0K1.valueNum MellinOddKKFifthRadialChargeThreeShellR0K1.valueDen
    MellinOddKKFifthRadialChargeThreeShellR1K1.value MellinOddKKFifthRadialChargeThreeShellR1K1.valueNum MellinOddKKFifthRadialChargeThreeShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:5≤u):direct (7/2) (2*u) 5 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFifthRadialChargeThreeShellR0K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFifthRadialChargeThreeShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  rw [E0,E1,sum1 J0]

#print axioms direct1
def W2 (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)^2*(112*J^4 + 1568*J^3 + 7384*J^2 + 13272*J + 7539)/((J + 2)*(J + 3)*(J + 4)*(J + 5)*(2*J - 3)*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(688128*J + 688128))

theorem sum2 {J:ℚ} (H:10≤J):
    MellinOddKKFifthRadialChargeThreeShellR0K2.value J+
    MellinOddKKFifthRadialChargeThreeShellR1K2.value J+
    MellinOddKKFifthRadialChargeThreeShellR2K2.value J=W2 J:=by
  unfold MellinOddKKFifthRadialChargeThreeShellR0K2.value MellinOddKKFifthRadialChargeThreeShellR0K2.valueNum MellinOddKKFifthRadialChargeThreeShellR0K2.valueDen
    MellinOddKKFifthRadialChargeThreeShellR1K2.value MellinOddKKFifthRadialChargeThreeShellR1K2.valueNum MellinOddKKFifthRadialChargeThreeShellR1K2.valueDen
    MellinOddKKFifthRadialChargeThreeShellR2K2.value MellinOddKKFifthRadialChargeThreeShellR2K2.valueNum MellinOddKKFifthRadialChargeThreeShellR2K2.valueDen W2
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct2 (u:ℕ) (H:5≤u):direct (7/2) (2*u) 5 (2*(u-2))=W2 (2*u:ℕ):=by
  have G:10≤2*u:=by omega
  have J0:(10:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-2))/2=2 by omega,min_eq_right (by decide:2≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFifthRadialChargeThreeShellR0K2.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKFifthRadialChargeThreeShellR1K2.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  have E2:=MellinOddKKFifthRadialChargeThreeShellR2K2.exact u H
  norm_num only [Nat.cast_ofNat] at E2
  rw [E0,E1,E2,sum2 J0]

#print axioms direct2
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeInteriorWaves
