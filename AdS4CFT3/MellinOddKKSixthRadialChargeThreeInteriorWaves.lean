import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR0K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR1K1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR0K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR1K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR2K2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR0K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR1K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR2K3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeShellR3K3
/-!
# Actual interior waves at physical charge 3, original depth 6

Each regular intermediate even-spin wave is an exact sum of
the independently verified original radial shells with true
marked column and absolute normalization. Clipped spins use
distinct direct physical traces.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInteriorWaves
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:=-J*(J - 1)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(J + 14)*(J + 15)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)*(28*J^2 + 280*J + 465)/((J + 3)*(J + 4)^2*(J + 5)^2*(J + 6)*(2*J - 1)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(2*J + 21)*(14092861440*J + 28185722880))

theorem sum1 {J:ℚ} (H:12≤J):
    MellinOddKKSixthRadialChargeThreeShellR0K1.value J+
    MellinOddKKSixthRadialChargeThreeShellR1K1.value J=W1 J:=by
  unfold MellinOddKKSixthRadialChargeThreeShellR0K1.value MellinOddKKSixthRadialChargeThreeShellR0K1.valueNum MellinOddKKSixthRadialChargeThreeShellR0K1.valueDen
    MellinOddKKSixthRadialChargeThreeShellR1K1.value MellinOddKKSixthRadialChargeThreeShellR1K1.valueNum MellinOddKKSixthRadialChargeThreeShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:6≤u):direct (7/2) (2*u) 6 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:12≤2*u:=by omega
  have J0:(12:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤6),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKSixthRadialChargeThreeShellR0K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKSixthRadialChargeThreeShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  rw [E0,E1,sum1 J0]

#print axioms direct1
def W2 (J:ℚ):ℚ:=J*(J - 3)*(J - 2)*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)^2*(2*J + 9)^2*(112*J^4 + 1792*J^3 + 9416*J^2 + 17984*J + 10503)/((J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(2*J - 3)*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(2*J + 19)*(88080384*J + 88080384))

theorem sum2 {J:ℚ} (H:12≤J):
    MellinOddKKSixthRadialChargeThreeShellR0K2.value J+
    MellinOddKKSixthRadialChargeThreeShellR1K2.value J+
    MellinOddKKSixthRadialChargeThreeShellR2K2.value J=W2 J:=by
  unfold MellinOddKKSixthRadialChargeThreeShellR0K2.value MellinOddKKSixthRadialChargeThreeShellR0K2.valueNum MellinOddKKSixthRadialChargeThreeShellR0K2.valueDen
    MellinOddKKSixthRadialChargeThreeShellR1K2.value MellinOddKKSixthRadialChargeThreeShellR1K2.valueNum MellinOddKKSixthRadialChargeThreeShellR1K2.valueDen
    MellinOddKKSixthRadialChargeThreeShellR2K2.value MellinOddKKSixthRadialChargeThreeShellR2K2.valueNum MellinOddKKSixthRadialChargeThreeShellR2K2.valueDen W2
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct2 (u:ℕ) (H:6≤u):direct (7/2) (2*u) 6 (2*(u-2))=W2 (2*u:ℕ):=by
  have G:12≤2*u:=by omega
  have J0:(12:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-2))/2=2 by omega,min_eq_right (by decide:2≤6),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKSixthRadialChargeThreeShellR0K2.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKSixthRadialChargeThreeShellR1K2.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  have E2:=MellinOddKKSixthRadialChargeThreeShellR2K2.exact u H
  norm_num only [Nat.cast_ofNat] at E2
  rw [E0,E1,E2,sum2 J0]

#print axioms direct2
def W3 (J:ℚ):ℚ:=(5 - J)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(4928*J^6 + 88704*J^5 + 603152*J^4 + 1915584*J^3 + 2810588*J^2 + 1543080*J + 82875)/((J + 2)*(J + 4)*(J + 5)*(2*J - 5)*(2*J - 3)*(2*J - 1)*(2*J + 13)*(2*J + 15)*(2*J + 17)*(11354112*J + 11354112))

theorem sum3 {J:ℚ} (H:12≤J):
    MellinOddKKSixthRadialChargeThreeShellR0K3.value J+
    MellinOddKKSixthRadialChargeThreeShellR1K3.value J+
    MellinOddKKSixthRadialChargeThreeShellR2K3.value J+
    MellinOddKKSixthRadialChargeThreeShellR3K3.value J=W3 J:=by
  unfold MellinOddKKSixthRadialChargeThreeShellR0K3.value MellinOddKKSixthRadialChargeThreeShellR0K3.valueNum MellinOddKKSixthRadialChargeThreeShellR0K3.valueDen
    MellinOddKKSixthRadialChargeThreeShellR1K3.value MellinOddKKSixthRadialChargeThreeShellR1K3.valueNum MellinOddKKSixthRadialChargeThreeShellR1K3.valueDen
    MellinOddKKSixthRadialChargeThreeShellR2K3.value MellinOddKKSixthRadialChargeThreeShellR2K3.valueNum MellinOddKKSixthRadialChargeThreeShellR2K3.valueDen
    MellinOddKKSixthRadialChargeThreeShellR3K3.value MellinOddKKSixthRadialChargeThreeShellR3K3.valueNum MellinOddKKSixthRadialChargeThreeShellR3K3.valueDen W3
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct3 (u:ℕ) (H:6≤u):direct (7/2) (2*u) 6 (2*(u-3))=W3 (2*u:ℕ):=by
  have G:12≤2*u:=by omega
  have J0:(12:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-3))/2=3 by omega,min_eq_right (by decide:3≤6),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKSixthRadialChargeThreeShellR0K3.exact u H
  norm_num only [Nat.cast_ofNat] at E0
  have E1:=MellinOddKKSixthRadialChargeThreeShellR1K3.exact u H
  norm_num only [Nat.cast_ofNat] at E1
  have E2:=MellinOddKKSixthRadialChargeThreeShellR2K3.exact u H
  norm_num only [Nat.cast_ofNat] at E2
  have E3:=MellinOddKKSixthRadialChargeThreeShellR3K3.exact u H
  norm_num only [Nat.cast_ofNat] at E3
  rw [E0,E1,E2,E3,sum3 J0]

#print axioms direct3
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInteriorWaves
