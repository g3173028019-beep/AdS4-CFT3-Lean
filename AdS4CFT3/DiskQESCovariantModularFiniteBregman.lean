import AdS4CFT3.DiskQESCovariantModularHessian

/-!
# Finite nonuniform cone modular Bregman response

For two positive inverse cuts b,c, subtract the exact tangent
shape variation at b from the true modular expectation at c.
The remainder is supported only on the interval between the
two physical radial cutoffs, with a weight vanishing at c's rim.
This is an exact finite-amplitude formula for arbitrary signed
continuous stress, not a quadratic approximation or an entropy
inequality. If the stress in that interval is nonnegative its
Bregman response is nonnegative, and strictly positive for a
positive stress and a genuine change of the ray cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def rayRemainder (T : ℝ→ℝ) (b c : ℝ) :=
  2*π*∫r in b⁻¹..c⁻¹,r^2*(1-c*r)*T r

theorem weighted_primitive {T : ℝ→ℝ} (C : Continuous T) (c x : ℝ) :
    (∫r in (0:ℝ)..x,r^2*(1-c*r)*T r)=primitive 2 T x-c*primitive 3 T x := by
  have H (n : ℕ) : Continuous (fun r:ℝ=>r^n*T r):=(continuous_id.pow n).mul C
  have E (r : ℝ) : r^2*(1-c*r)*T r=r^2*T r-c*(r^3*T r) := by ring
  simp_rw [E]
  rw [intervalIntegral.integral_sub (f:=fun r=>r^2*T r) (g:=fun r=>c*(r^3*T r))
      ((H 2).intervalIntegrable ..) (((H 3).const_mul c).intervalIntegrable ..),intervalIntegral.integral_const_mul]
  rfl

theorem exact_ray_remainder {T : ℝ→ℝ} (C : Continuous T) (b c : ℝ) :
    rayCharge T c-rayCharge T b-(c-b)*rayForce T b=rayRemainder T b c := by
  have H : Continuous (fun r:ℝ=>r^2*(1-c*r)*T r):=by fun_prop
  have I : IntervalIntegrable (fun r=>r^2*(1-c*r)*T r) volume 0 b⁻¹ := H.intervalIntegrable ..
  have J : IntervalIntegrable (fun r=>r^2*(1-c*r)*T r) volume b⁻¹ c⁻¹ := H.intervalIntegrable ..
  have E:=intervalIntegral.integral_add_adjacent_intervals I J
  unfold rayRemainder
  rw [charge_split C,charge_split C]
  have D : (∫r in b⁻¹..c⁻¹,r^2*(1-c*r)*T r)=
    (primitive 2 T c⁻¹-c*primitive 3 T c⁻¹)-(primitive 2 T b⁻¹-c*primitive 3 T b⁻¹) := by
    rw [weighted_primitive C c b⁻¹,weighted_primitive C c c⁻¹] at E
    linarith only [E]
  rw [D]; unfold rayForce; ring

theorem ray_remainder_nonneg {T : ℝ→ℝ} {b c : ℝ} (B : 0<b) (C : 0<c)
    (H : ∀r∈uIcc b⁻¹ c⁻¹,0≤T r) : 0≤rayRemainder T b c := by
  unfold rayRemainder; apply mul_nonneg (mul_nonneg (by norm_num) pi_pos.le)
  by_cases E:b⁻¹≤c⁻¹
  · apply intervalIntegral.integral_nonneg E
    intro r R
    have P := H r (by rwa [uIcc_of_le E])
    have Q : c*r≤1 := by
      have F:=mul_le_mul_of_nonneg_left R.2 C.le
      rw [mul_inv_cancel₀ C.ne'] at F; exact F
    exact mul_nonneg (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Q)) P
  · rw [intervalIntegral.integral_symm,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg (le_of_not_ge E)
    intro r R
    have P := H r (by rwa [uIcc_of_ge (le_of_not_ge E)])
    have Q : 1≤c*r := by
      have F:=mul_le_mul_of_nonneg_left R.1 C.le
      rw [mul_inv_cancel₀ C.ne'] at F; exact F
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (sub_nonpos.mpr Q)) P)

theorem ray_remainder_strict {T : ℝ→ℝ} (C0 : Continuous T) {b c : ℝ} (B : 0<b) (C : 0<c)
    (N : b≠c) (H : ∀r∈uIoo b⁻¹ c⁻¹,0<T r) : 0<rayRemainder T b c := by
  have X : b⁻¹≠c⁻¹:=by intro E; apply N; exact inv_injective E
  unfold rayRemainder; apply mul_pos (mul_pos two_pos pi_pos)
  have D : Continuous (fun r:ℝ=>r^2*(1-c*r)*T r):=by fun_prop
  rcases lt_or_gt_of_ne X with E|E
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on (D.intervalIntegrable ..) _ E
    intro r R
    have P := H r (by rwa [uIoo_of_le E.le])
    have Q : c*r<1 := by
      have F:=mul_lt_mul_of_pos_left R.2 C
      rw [mul_inv_cancel₀ C.ne'] at F; exact F
    have R0 : 0<r:=(inv_pos.mpr B).trans R.1
    exact mul_pos (mul_pos (sq_pos_of_pos R0) (sub_pos.mpr Q)) P
  · rw [intervalIntegral.integral_symm,←intervalIntegral.integral_neg]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (D.neg.intervalIntegrable ..) _ E
    intro r R
    have P:=H r (by rwa [uIoo_of_ge E.le])
    have Q : 1<c*r := by
      have F:=mul_lt_mul_of_pos_left R.1 C
      rw [mul_inv_cancel₀ C.ne'] at F; exact F
    have R0 : 0<r:=(inv_pos.mpr C).trans R.1
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos R0) (sub_neg.mpr Q)) P)

#print axioms exact_ray_remainder
#print axioms ray_remainder_nonneg
#print axioms ray_remainder_strict
end AdS4CFT3.DiskQES.ConeModular
