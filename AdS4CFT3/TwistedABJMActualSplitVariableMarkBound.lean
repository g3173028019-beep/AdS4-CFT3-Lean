import AdS4CFT3.TwistedABJMActualSplitUniformAngleKernel
/-! # Exponentially localized variable-mark error with no wall margin

The true angular modulus grows only logarithmically at t=0.
On multiplying by |t|, it has the uniform integrable bound
 |t| log[(cosh t+1)/(cosh t−1)] ≤ 16 exp(−|t|/2)  (t≠0).
For macroscopically Lipschitz trial marks, their pairwise difference
is bounded by the actual microscopic separation times the scaled
Lipschitz constant. Thus the true frozen-varying angular-kernel error
is uniformly exponentially localized, including arbitrarily short
nonzero radial separations and both asymmetric angular matter walls.
At a coincident radial point the mark difference is zero.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Real Set

theorem actual_split_log_angle_modulus_positive(t:ℝ)(T:t≠0):
    0≤actualSplitLogAngleModulus t:=by
  have C:0<Real.cosh t-1:=sub_pos.mpr (Real.one_lt_cosh.mpr T)
  unfold actualSplitLogAngleModulus
  exact Real.log_nonneg ((le_div_iff₀ C).mpr (by linarith))

theorem actual_split_log_modulus_exp_form(r:ℝ)(R:0<r):
    actualSplitLogAngleModulus r=
      2*Real.log ((1+Real.exp (-r))/(1-Real.exp (-r))):=by
  let z:=Real.exp (-r)
  have Z:0<z:=Real.exp_pos _
  have Z1:z<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr R)
  have E:Real.exp r=z⁻¹:=by unfold z;rw [Real.exp_neg,inv_inv]
  have F:(Real.cosh r+1)/(Real.cosh r-1)=((1+z)/(1-z))^2:=by
    have C:Real.cosh r>1:=Real.one_lt_cosh.mpr R.ne'
    rw [Real.cosh_eq,E]
    change ((z⁻¹+z)/2+1)/((z⁻¹+z)/2-1)=_
    have H1:(z⁻¹+z)/2+1=(1+z)^2/(2*z):=by field_simp [Z.ne'];ring
    have H2:(z⁻¹+z)/2-1=(1-z)^2/(2*z):=by field_simp [Z.ne'];ring
    rw [H1,H2]
    field_simp [Z.ne',(sub_pos.mpr Z1).ne']
  unfold actualSplitLogAngleModulus
  rw [F,Real.log_pow]
  ring

theorem actual_split_angle_modulus_times_radius_bound(r:ℝ)(R:0<r):
    r*actualSplitLogAngleModulus r≤16*Real.exp (-r/2):=by
  let z:=Real.exp (-r)
  let q:ℝ:=(1+z)/(1-z)
  have Z:0<z:=Real.exp_pos _
  have Z1:z<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr R)
  have D:0<1-z:=sub_pos.mpr Z1
  have Q:0<q:=div_pos (by positivity) D
  have E:z*Real.exp r=1:=by unfold z;rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have L:(1+r)*z≤1:=by
    have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) Z.le
    rw [mul_comm (Real.exp r),E] at H
    simpa [add_comm] using H
  have M:actualSplitLogAngleModulus r=2*Real.log q:=actual_split_log_modulus_exp_form r R
  rw [M]
  by_cases H:r≤1
  · have B:r≤2*(1-z):=by
      have C:=mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith) D.le
      nlinarith [L,C]
    have Q1:q≤4/r:=by
      unfold q
      apply (div_le_div_iff₀ D R).mpr
      nlinarith [B,mul_le_mul_of_nonneg_right Z1.le R.le]
    have Log:=Real.log_le_log Q Q1
    rw [Real.log_div (by norm_num:(4:ℝ)≠0) R.ne'] at Log
    have Hr:0≤Real.log 4:=Real.log_nonneg (by norm_num)
    have U:=mul_le_mul_of_nonneg_right H Hr
    have V:=Real.log_le_sub_one_of_pos (show 0<1/r by positivity)
    rw [Real.log_div one_ne_zero R.ne',Real.log_one,zero_sub] at V
    have W:=mul_le_mul_of_nonneg_left V R.le
    have F:r*(1/r-1)=1-r:=by field_simp [R.ne']
    rw [F] at W
    have C:=Real.log_le_sub_one_of_pos (show 0<(4:ℝ) by norm_num)
    have e0:1/2≤Real.exp (-r/2):=by linarith [Real.add_one_le_exp (-r/2)]
    have M:=mul_le_mul_of_nonneg_left Log R.le
    nlinarith [M,U,W,C,e0,R]
  · have H1:1≤r:=le_of_lt (lt_of_not_ge H)
    have Z2:z≤1/2:=by nlinarith [mul_nonneg (sub_nonneg.mpr H1) Z.le,L]
    have Q1:q-1≤4*z:=by
      have F:q-1=2*z/(1-z):=by unfold q;field_simp [D.ne'];ring
      rw [F]
      apply (div_le_iff₀ D).mpr
      nlinarith [mul_nonneg Z.le (show 0≤1/2-z by linarith)]
    have Log:Real.log q≤4*z:=(Real.log_le_sub_one_of_pos Q).trans Q1
    have G:=mul_le_mul_of_nonneg_left Log R.le
    have H2:r≤2*Real.exp (r/2):=by linarith [Real.add_one_le_exp (r/2)]
    have I:=mul_le_mul_of_nonneg_right H2 Z.le
    have E2:Real.exp (r/2)*z=Real.exp (-r/2):=by unfold z;rw [←Real.exp_add];congr 1;ring
    rw [mul_assoc, E2] at I
    nlinarith [G,I]

theorem actual_split_angle_modulus_times_abs_bound(t:ℝ)(T:t≠0):
    |t| *actualSplitLogAngleModulus t≤16*Real.exp (-|t|/2):=by
  have H:=actual_split_angle_modulus_times_radius_bound |t| (abs_pos.mpr T)
  unfold actualSplitLogAngleModulus at H ⊢
  rwa [Real.cosh_abs] at H

theorem actual_split_kernel_frozen_mark_error(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (t α β M:ℝ)(M0:0≤M)(A:α∈actualSplitAllowedAngles a b)(B:β∈actualSplitAllowedAngles a b)
    (D:|β-α|≤M*|t|):
    |actualSplitPhysicalKernel a b β t-actualSplitPhysicalKernel a b α t|≤
      (8*M/Real.pi)*Real.exp (-|t|/2):=by
  by_cases T:t=0
  · rw [T,abs_zero,mul_zero] at D
    have E:β=α:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm D (abs_nonneg _)))
    rw [E,sub_self,abs_zero]
    positivity
  · have L:=actual_split_kernel_angle_lipschitz a b P t α β T A B
    have Q:=mul_le_mul_of_nonneg_left D (div_nonneg (actual_split_log_angle_modulus_positive t T) (show 0≤2*Real.pi by positivity))
    have Bound:=actual_split_angle_modulus_times_abs_bound t T
    calc
      _≤actualSplitLogAngleModulus t/(2*Real.pi)*(M*|t|):=L.trans Q
      _=M/(2*Real.pi)*(|t| *actualSplitLogAngleModulus t):=by ring
      _≤M/(2*Real.pi)*(16*Real.exp (-|t|/2)):=mul_le_mul_of_nonneg_left Bound (by positivity)
      _=_:=by ring

#print axioms actual_split_angle_modulus_times_abs_bound
#print axioms actual_split_kernel_frozen_mark_error
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
