import AdS4CFT3.ThermalHairHomogeneousLegacyRegularMetricTangent
import AdS4CFT3.ThermalHairHomogeneousActualStaticMetricAssembly

/-!
# Genuine original regular metric tangent assembles the actual metric/BF packet

The old real regular tangent record has already
checked its actual scalar, original lapse jet and
normalized lapse, and exact original mass blackening.
The actual physical packet follows by assembling
these same data through the original static
Einstein–KG rows and full BF terminal limits.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem LegacyRegularMetricTangent.actual_metric_packet
    {P:PhysicalWeylProblem} {D F φ v1 v2:ℝ→ℝ} {a J uH:ℝ}
    (Q:LegacyRegularMetricTangent P D F φ v1 v2 a J uH)
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    ∃α β:ℂ,ActualStaticMetricSolution P a J α β uH Q.scalar Q.lapse∧
      EqOn Q.blackening (actualStaticBlackeningVariation P J Q.scalar) (Ioi P.R):=by
  obtain ⟨α,β,F⟩:=(Q.actual_scalar A B T).actual_static_metric_assemble B T
    Q.actual_scalar_tip_derivative Q.actual_lapse_continuous Q.actual_lapse_UV_zero Q.actual_lapse_jet
  exact ⟨α,β,F,Q.actual_blackening_match B⟩

#print axioms LegacyRegularMetricTangent.actual_metric_packet
end AdS4CFT3.Scalar.Thermal.Homogeneous
