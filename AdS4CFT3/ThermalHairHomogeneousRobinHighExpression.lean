import Mathlib

/-! Precise large-growth logarithmic high-frequency bound divergence. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem actual_homogeneous_Robin_bound_expression_atBot {μ C D:ℝ} (mp:0<μ):
    Tendsto (fun n:ℝ=>n/Real.sqrt (n^2-C)-Real.log (n/μ)+D/n^2) atTop atBot:=by
  have N:Tendsto (fun n:ℝ=>n⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have SQ:Tendsto (fun n:ℝ=>1-C*(n⁻¹)^2) atTop (𝓝 1):=by
    simpa only [zero_pow (by norm_num : 2≠0),mul_zero,sub_zero] using ((N.pow 2).const_mul C).const_sub 1
  have rt:Tendsto (fun n:ℝ=>1/Real.sqrt (1-C*(n⁻¹)^2)) atTop (𝓝 1):=by
    have J:=Real.continuous_sqrt.continuousAt.tendsto.comp SQ
    simpa only [Function.comp_apply,Real.sqrt_one,one_div,inv_one] using J.inv₀ (by simpa only [Real.sqrt_one] using (one_ne_zero: (1:ℝ)≠0))
  have first:Tendsto (fun n:ℝ=>n/Real.sqrt (n^2-C)) atTop (𝓝 1):=by
    apply rt.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n np
    have factor:n^2-C=n^2*(1-C*(n⁻¹)^2):=by field_simp [np.ne'] <;> ring
    rw [factor,Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq_eq_abs,abs_of_pos np]
    simpa only [mul_one] using (mul_div_mul_left (1:ℝ) (Real.sqrt (1-C*(n⁻¹)^2)) np.ne').symm
  have log:Tendsto (fun n:ℝ=>Real.log (n/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have inv:Tendsto (fun n:ℝ=>D/n^2) atTop (𝓝 0):=by
    apply (show Tendsto (fun n:ℝ=>D*(n⁻¹)^2) atTop (𝓝 0)
      by simpa only [zero_pow (by norm_num : 2≠0),mul_zero] using (N.pow 2).const_mul D).congr'
    filter_upwards with r
    ring
  have M:Tendsto (fun n:ℝ=>n/Real.sqrt (n^2-C)+D/n^2) atTop (𝓝 1):=by
    simpa only [add_zero] using first.add inv
  apply tendsto_atBot.2
  intro b
  filter_upwards [M.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2)),log.eventually (eventually_ge_atTop (2-b))] with n mn ln
  linarith

#print axioms actual_homogeneous_Robin_bound_expression_atBot
end AdS4CFT3.Scalar.Thermal.Homogeneous
