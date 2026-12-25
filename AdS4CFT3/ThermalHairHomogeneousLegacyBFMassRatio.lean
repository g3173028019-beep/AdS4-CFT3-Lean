import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates

/-!
# Finite physical BF-renormalized mass implies m(r)/r→0

For a genuine BF-scaled scalar X=α log(r/μ)+β+o(1),
the local mass counterterm is O(log² r). A finite
renormalized cutoff energy therefore implies the
actual unsubtracted mass grows sublinearly:
m/r→0. This is the precise metric asymptotic needed
to identify the original hyperbolic mass geometry's
compact redshift limit, not an assumption that the
bare mass itself converges. It applies to the
historical finite-energy nonlinear hair family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_BF_square_over_radius_zero {μ α β:ℝ} (mp:0<μ) {X:ℝ→ℝ}
    (H:Tendsto (fun r=>X r-α*Real.log (r/μ)) atTop (𝓝 β)):
    Tendsto (fun r=>X r^2/r) atTop (𝓝 0):=by
  have W:=finite_log_trace_small_power mp (show (0:ℝ)<1/2 by norm_num) H
  apply (show Tendsto (fun r=>(X r/r^(1/2:ℝ))^2) atTop (𝓝 0)
      by simpa only [zero_pow (by norm_num:2≠0)] using W.pow 2).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [←Real.sqrt_eq_rpow,div_pow,Real.sq_sqrt hr.le]

theorem actual_BF_energy_sublinear_mass
    {μ γ α β E:ℝ} (mp:0<μ) (gn:γ≠0) {X m:ℝ→ℝ}
    (H:Tendsto (fun r=>X r-α*Real.log (r/μ)) atTop (𝓝 β))
    (F:Tendsto (fun r=>m r/γ+(3/4-1/(2*Real.log (r/μ)))*X r^2) atTop (𝓝 E)):
    Tendsto (fun r=>m r/r) atTop (𝓝 0):=by
  have X2:=actual_BF_square_over_radius_zero mp H
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have inv:=tendsto_inv_atTop_zero.comp (L.const_mul_atTop (by norm_num:0<(2:ℝ)))
  have coeff:Tendsto (fun r=>3/4-1/(2*Real.log (r/μ))) atTop (𝓝 (3/4:ℝ)):=by
    simpa only [Function.comp_def,one_div,sub_zero] using inv.const_sub (3/4:ℝ)
  have F0:=F.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have Q:=(F0.sub (coeff.mul X2)).const_mul γ
  simp only [mul_zero,sub_zero] at Q
  apply Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  field_simp [gn,hr.ne'] <;> ring

#print axioms actual_BF_square_over_radius_zero
#print axioms actual_BF_energy_sublinear_mass
end AdS4CFT3.Scalar.Thermal.Homogeneous
