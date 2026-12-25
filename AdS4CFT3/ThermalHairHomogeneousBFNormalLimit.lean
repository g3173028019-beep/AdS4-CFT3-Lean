import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints

/-! Strong physical BF logarithmic normal implies its unweighted slope limit. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_BF_normal_limit {μ:ℝ} (mp:0<μ) {s:ℝ→ℝ}
    {ψ η:ℝ→ℂ} {α β:ℂ} (F:HomogeneousBFTrace μ s ψ η α β):
    Tendsto (homogeneousBFNormal s ψ η) atTop (𝓝 α):=by
  let N:=homogeneousBFNormal s ψ η
  let L:=dynBFLog μ
  have sc:Scale L dynBFWeight:=(actual_BF_boundary_weight mp).toScale
  apply (show Tendsto (fun r=>L r*(N r-α)*(L r)⁻¹+α) atTop (𝓝 α)
    by simpa only [zero_mul,mul_zero,zero_add] using (F.normal.mul sc.inverse).add_const α).congr'
  filter_upwards [sc.nonzero] with r ne
  field_simp [ne] <;> ring

#print axioms actual_homogeneous_BF_normal_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
