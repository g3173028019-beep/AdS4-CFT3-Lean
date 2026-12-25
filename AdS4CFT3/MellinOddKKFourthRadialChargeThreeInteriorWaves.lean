import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR0K1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR1K1
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR0K2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR1K2
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellR2K2
/-!
# True two interior fourth-depth p3 Ward waves, regular spins

The k=1 and k=2 original physical readouts contain respectively
two and three actual pruned radial shells. Their exact rational
sum is obtained from the independently verified marked profile
and finite inverse, with the true original normalization.
Clipped J=2,4,6 endpoints remain a separate physical task.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeInteriorWaves
open Finset
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKPrunedShellPhysicalTransfer (direct)
noncomputable section

def W1 (J:ℚ):ℚ:= -J*(J-1)*(J+7)*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+7)^2*(2*J+9)^2*(28*J^2+224*J+349)/
  (688128*(J+2)*(J+3)*(J+4)^2*(J+5)*(2*J-1)*(2*J+13)*(2*J+15)*(2*J+17))

def W2 (J:ℚ):ℚ:=J*(J-3)*(J-2)*(J-1)*(J+6)*(J+7)*(J+8)*(J+9)*
    (112*J^4+1344*J^3+5576*J^2+9264*J+5063)/
  (7168*(J+1)*(J+2)*(J+4)*(J+5)*(2*J-3)*(2*J-1)*(2*J+13)*(2*J+15))

theorem sum1 {J:ℚ} (H:8≤J):
    MellinOddKKFourthRadialChargeThreeShellR0K1.value J+
      MellinOddKKFourthRadialChargeThreeShellR1K1.value J=W1 J:=by
  unfold MellinOddKKFourthRadialChargeThreeShellR0K1.value
    MellinOddKKFourthRadialChargeThreeShellR0K1.valueNum MellinOddKKFourthRadialChargeThreeShellR0K1.valueDen
    MellinOddKKFourthRadialChargeThreeShellR1K1.value
    MellinOddKKFourthRadialChargeThreeShellR1K1.valueNum MellinOddKKFourthRadialChargeThreeShellR1K1.valueDen W1
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem sum2 {J:ℚ} (H:8≤J):
    MellinOddKKFourthRadialChargeThreeShellR0K2.value J+
      MellinOddKKFourthRadialChargeThreeShellR1K2.value J+
      MellinOddKKFourthRadialChargeThreeShellR2K2.value J=W2 J:=by
  unfold MellinOddKKFourthRadialChargeThreeShellR0K2.value
    MellinOddKKFourthRadialChargeThreeShellR0K2.valueNum MellinOddKKFourthRadialChargeThreeShellR0K2.valueDen
    MellinOddKKFourthRadialChargeThreeShellR1K2.value
    MellinOddKKFourthRadialChargeThreeShellR1K2.valueNum MellinOddKKFourthRadialChargeThreeShellR1K2.valueDen
    MellinOddKKFourthRadialChargeThreeShellR2K2.value
    MellinOddKKFourthRadialChargeThreeShellR2K2.valueNum MellinOddKKFourthRadialChargeThreeShellR2K2.valueDen W2
  have J0:0≤J:=by linarith
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem direct1 (u:ℕ) (H:4≤u):direct (7/2) (2*u) 4 (2*(u-1))=W1 (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-1))/2=1 by omega,min_eq_right (by decide:1≤4),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFourthRadialChargeThreeShellR0K1.exact u H
  have E1:=MellinOddKKFourthRadialChargeThreeShellR1K1.exact u H
  norm_num only [Nat.cast_ofNat] at E0 E1
  rw [E0,E1,sum1 J0]

theorem direct2 (u:ℕ) (H:4≤u):direct (7/2) (2*u) 4 (2*(u-2))=W2 (2*u:ℕ):=by
  have G:8≤2*u:=by omega
  have J0:(8:ℚ)≤(2*u:ℕ):=by exact_mod_cast G
  unfold direct
  rw [show (2*u-2*(u-2))/2=2 by omega,min_eq_right (by decide:2≤4),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=MellinOddKKFourthRadialChargeThreeShellR0K2.exact u H
  have E1:=MellinOddKKFourthRadialChargeThreeShellR1K2.exact u H
  have E2:=MellinOddKKFourthRadialChargeThreeShellR2K2.exact u H
  norm_num only [Nat.cast_ofNat] at E0 E1 E2
  rw [E0,E1,E2,sum2 J0]

theorem actualOne (u:ℕ) (H:4≤u):transfer 3 0 (2*u) 4 (2*(u-1))=head₀ 3 0 (2*u)*W1 (2*u:ℕ):=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 u 4 (2*(u-1)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at E
  rw [E,direct1 u H]

theorem actualTwo (u:ℕ) (H:4≤u):transfer 3 0 (2*u) 4 (2*(u-2))=head₀ 3 0 (2*u)*W2 (2*u:ℕ):=by
  have E:=MellinOddKKPrunedShellPhysicalTransfer.actual_in_band 3 0 u 4 (2*(u-2)) (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at E
  rw [E,direct2 u H]

#print axioms actualOne
#print axioms actualTwo
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeInteriorWaves
