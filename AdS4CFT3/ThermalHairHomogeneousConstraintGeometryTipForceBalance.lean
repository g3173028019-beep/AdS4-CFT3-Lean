import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryBackgroundCompletion
import AdS4CFT3.ThermalHairPolarDynamicStaticPositiveGeometry

/-!
# Physical KG horizon force balance follows from the actual constraint geometry

The compactification theorem requires D_H b_H=k p_H.
Derive this directly from the original constraint
geometry and the true one-sided horizon jets, without
already assuming a WeylBackground package (which
would be circular when constructing that package
from the original real nonlinear family).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem geometry_real_KG_expanded
    {R γ:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ) {r:ℝ} (hr:R<r):
    2*r*s r*p r+r^2*deriv s r*p r+r^2*s r*deriv p r=r^2*d r*b r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have SD:DifferentiableAt ℝ s r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)).differentiableAt
  have PD:DifferentiableAt ℝ p r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.gradient r hr)).differentiableAt
  have E:=(((I.fun_pow 2).fun_mul SD.hasDerivAt.ofReal_comp).fun_mul PD.hasDerivAt.ofReal_comp).unique
    (constraint_geometry_scalar_momentum_row G hr)
  have e:=congrArg Complex.re E
  simp [realLift,Complex.add_re,Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] at e
  linear_combination e

theorem geometry_horizon_KG_force_balance
    {R γ k d₀ p₀ p₁ l B₀ U₀:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ)
    (T:HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p b M):
    d₀*B₀=k*p₀:=by
  obtain ⟨S,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T G
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have H:=((((I.const_mul 2).mul S).mul T.scalarTip).add
    (((I.pow 2).mul T.normalSpeed).mul T.scalarTip)).add
    (((I.pow 2).mul S).mul T.scalarNormal)
  simp only [zero_mul,mul_zero,zero_add,add_zero] at H
  have Q:=((I.pow 2).mul T.lapseTip).mul T.potentialTip
  have E:=tendsto_nhds_unique Q (H.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact geometry_real_KG_expanded G hr))
  nlinarith [mul_pos T.radius T.radius]

#print axioms geometry_horizon_KG_force_balance
end AdS4CFT3.Scalar.Thermal.Homogeneous
