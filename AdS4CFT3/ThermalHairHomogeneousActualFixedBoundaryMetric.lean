import AdS4CFT3.ThermalHairHomogeneousActualRegularEFMetric
import AdS4CFT3.ThermalHairHomogeneousActualEFBoundaryMetric

/-!
# The actual normalized regular homogeneous EF perturbation keeps the boundary metric fixed

The original EF metric perturbation has physical conformal
boundary source δg_vv/r². The true momentum constraint gives
δF/r²→0, the boundary time gauge is ρ→0, and F/r²→1,
D→1. This proves δg_vv/r²→0 and δg_vr→0 for the genuine
normalized regular metric. The spatial areal components are
fixed exactly, not only asymptotically. Thus the scalar retarded
channel uses a fixed boundary geometry.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_EF_fixed_boundary_metric_from_lapse
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {f ρ:ℝ→ℂ}
    (F:Tendsto (fun r:ℝ=>f r/(r:ℂ)^2) atTop (𝓝 0))
    (Dρ:Tendsto ρ atTop (𝓝 0)):
    Tendsto (fun r:ℝ=>efMetricVariationVV (realLift P.d) (realLift P.s) f ρ r/(r:ℂ)^2)
      atTop (𝓝 0)∧
    Tendsto (efMetricVariationVR (realLift P.d) ρ) atTop (𝓝 0):=by
  have D:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  have D1:Tendsto (realLift P.d) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>(P.d r:ℂ)) _ _
    simpa only [Function.comp_def,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp D
  have hblack:=actual_homogeneous_blackening_scaled_limit B
  have V:=((D1.pow 2).neg).mul (F.add ((hblack.const_mul (2:ℂ)).mul Dρ))
  constructor
  · apply (show Tendsto (fun r:ℝ=>-(realLift P.d r)^2*
      (f r/(r:ℂ)^2+2*(black (realLift P.d) (realLift P.s) r/(r:ℂ)^2)*ρ r)) atTop (𝓝 0) by
        simpa only [Pi.neg_apply,mul_zero,zero_mul,add_zero,one_pow] using V).congr'
    filter_upwards with r
    unfold efMetricVariationVV
    ring
  · change Tendsto (fun r:ℝ=>realLift P.d r*ρ r) _ _
    simpa only [mul_zero] using D1.mul Dρ

theorem ActualHomogeneousJostData.actual_regular_EF_boundary_metric_fixed
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) {ρ:ℝ→ℂ}
    (Dρ:Tendsto ρ atTop (𝓝 0)):
    let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*J.h z r
    Tendsto (fun r:ℝ=>efMetricVariationVV (realLift P.d) (realLift P.s) f ρ r/(r:ℂ)^2)
      atTop (𝓝 0)∧
    Tendsto (efMetricVariationVR (realLift P.d) ρ) atTop (𝓝 0):=
  actual_EF_fixed_boundary_metric_from_lapse B (J.actual_EF_blackening_zero_boundary_metric_source B T zp) Dρ

#print axioms ActualHomogeneousJostData.actual_regular_EF_boundary_metric_fixed
end AdS4CFT3.Scalar.Thermal.Homogeneous
