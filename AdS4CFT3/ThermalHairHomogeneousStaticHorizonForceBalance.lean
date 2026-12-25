import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedSolution

/-!
# Genuine horizon KG force balance

The exact background Klein–Gordon momentum equation
(r²Sp)'=r² D b and finite horizon jets give
    D_H B_H=k p_H.
This physical regularity condition is necessary to
identify the scalar-induced surface-gravity variation
with the sourced static cross-Wronskian, rather than
with a formally independent scalar-potential datum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_background_KG_expanded {P:PhysicalWeylProblem} (B:WeylBackground P)
    {r:ℝ} (hr:P.R<r):
    2*r*P.s r*P.p r+r^2*deriv P.s r*P.p r+r^2*P.s r*deriv P.p r=
      r^2*P.d r*P.b r:=by
  have G:=actual_homogeneous_background B
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have S:DifferentiableAt ℝ P.s r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.speed r hr)).differentiableAt
  have D:DifferentiableAt ℝ P.p r:=by
    simpa only [realLift,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)).differentiableAt
  have E:=(((I.fun_pow 2).fun_mul S.hasDerivAt.ofReal_comp).fun_mul D.hasDerivAt.ofReal_comp).unique (G.KG r hr)
  have e:=congrArg Complex.re E
  simp [realLift,Complex.add_re,Complex.mul_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] at e
  linear_combination e

theorem actual_horizon_KG_force_balance
    {P:PhysicalWeylProblem} (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    d₀*B₀=k*p₀:=by
  obtain ⟨S,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have H:=((((I.const_mul 2).mul S).mul T.scalarTip).add
    (((I.pow 2).mul T.normalSpeed).mul T.scalarTip)).add
    (((I.pow 2).mul S).mul T.scalarNormal)
  simp only [zero_mul,mul_zero,zero_add,add_zero] at H
  have Q:=((I.pow 2).mul T.lapseTip).mul T.potentialTip
  have E:=tendsto_nhds_unique Q (H.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact actual_background_KG_expanded B hr))
  nlinarith [mul_pos T.radius T.radius]

#print axioms actual_horizon_KG_force_balance
end AdS4CFT3.Scalar.Thermal.Homogeneous
