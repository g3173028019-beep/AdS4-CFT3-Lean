import AdS4CFT3.ThermalHairHomogeneousActualStaticRenEnergy
import AdS4CFT3.ThermalHairHomogeneousActualStaticMetric

noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem ActualStaticMetricSolution.actual_static_mixed_energy
    {P:PhysicalWeylProblem} (B:WeylBackground P) {φ v ρ:ℝ→ℂ} {a J α β A D uH:ℂ}
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (H:ActualStaticMetricSolution P a J A D uH v ρ) (κ:ℝ):
    Tendsto (actualStaticMixedCutoffVariation P κ α A φ (actualStaticBlackeningVariation P J v) v) atTop
      (𝓝 (J/(P.g:ℂ)+((κ:ℂ)*α-β)*A)):=
  actual_static_mixed_energy_variation_limit B Bg H.BF H.charge κ

#print axioms ActualStaticMetricSolution.actual_static_mixed_energy
end AdS4CFT3.Scalar.Thermal.Homogeneous
