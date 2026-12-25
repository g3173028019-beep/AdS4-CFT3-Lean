import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalReciprocity

/-!
# True independent static thermal mode preserves the boundary metric

The actual charge J changes the normalizable blackening
coefficient, not the induced conformal metric. Using the
genuine scalar BF decay and radial background gradient,
the full static blackening variation divided by r² has
zero UV limit, including the separate thermal J/(rD)
term. Combined with the actual normalized lapse limit
ρ→0, the physical time-source and radial blackening
source vanish. Thus the thermal/scalar response is
computed at fixed conformal boundary geometry.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem ActualStaticMetricSolution.actual_static_blackening_boundary_source_zero
    {P:PhysicalWeylProblem} (B:WeylBackground P) {a J α β uH:ℂ} {v ρ:ℝ→ℂ}
    (H:ActualStaticMetricSolution P a J α β uH v ρ):
    Tendsto (fun r=>actualStaticBlackeningVariation P J v r/(r:ℂ)^2) atTop (𝓝 0):=by
  have F:=actual_homogeneous_blackening_scaled_limit B
  have p:=actual_homogeneous_radial_background_gradient_zero B
  have v0:=actual_static_scalar_BF_field_zero B H.BF
  have left:=((F.mul p).mul v0).const_mul (-2*(P.g:ℂ))
  have d:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  have D:Tendsto (realLift P.d) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>(P.d r:ℂ)) atTop (𝓝 1)
    simpa only [Function.comp_def,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp d
  have I:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have DI:=D.inv₀ one_ne_zero
  have right:=((I.pow 3).mul DI).const_mul (2*J)
  have E:=left.sub right
  simp only [mul_zero,zero_mul,sub_zero,Complex.ofReal_zero,zero_pow (by norm_num:3≠0),inv_one] at E
  apply E.congr'
  filter_upwards [eventually_gt_atTop P.R] with r hr
  change -2*(P.g:ℂ)*((black (realLift P.d) (realLift P.s) r/(r:ℂ)^2)*
    ((r:ℂ)*realLift P.p r)*v r)-2*J*((((r⁻¹:ℝ):ℂ)^3)*(realLift P.d r)⁻¹)=_
  unfold actualStaticBlackeningVariation staticArealBlackRebuild
  rw [Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (B.geom.radius.trans hr).ne',B.lapse r hr,realLift] <;> ring

theorem ActualStaticMetricSolution.actual_static_time_boundary_metric_source_zero
    {P:PhysicalWeylProblem} (B:WeylBackground P) {a J α β uH:ℂ} {v ρ:ℝ→ℂ}
    (H:ActualStaticMetricSolution P a J α β uH v ρ):
    Tendsto (fun r=>actualStaticBlackeningVariation P J v r/(r:ℂ)^2+
      2*black (realLift P.d) (realLift P.s) r/(r:ℂ)^2*ρ r) atTop (𝓝 0):=by
  have F:=actual_homogeneous_blackening_scaled_limit B
  have g:=H.actual_static_blackening_boundary_source_zero B
  have E:=g.add ((F.mul H.lapseUV).const_mul 2)
  simp only [mul_zero,zero_mul,add_zero] at E
  apply E.congr'
  filter_upwards with r
  ring

#print axioms ActualStaticMetricSolution.actual_static_time_boundary_metric_source_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
