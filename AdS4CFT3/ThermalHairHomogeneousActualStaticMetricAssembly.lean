import AdS4CFT3.ThermalHairHomogeneousActualStaticMetric

/-!
# Assemble any genuine regular forced scalar with its own normalized lapse

The physical forced scalar class already fixes a
unique exterior for the independent controls. If a
particular original family supplies its own physical
lapse variation satisfying the original gradient row
and fixed boundary time, keep that actual lapse,
rather than select a different one by an existential
reconstruction. The checked original metric
reconstruction then gives the entire static packet
and actual strong BF trace.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualStaticForcedSolution.actual_static_metric_assemble
    {P:PhysicalWeylProblem} (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J uH:ℂ} {v ρ:ℝ→ℂ} (X:ActualStaticForcedSolution P a J v)
    (tip:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH))
    (ρc:Continuous ρ) (ρuv:Tendsto ρ atTop (𝓝 0))
    (L:∀r>P.R,HasDerivAt ρ (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv v r) r):
    ∃α β:ℂ,ActualStaticMetricSolution P a J α β uH v ρ:=by
  obtain ⟨α,β,BF⟩:=X.actual_static_forced_scalar_BF B T
  obtain ⟨C1,K1,J1⟩:=actual_static_forced_master_reconstruct (actual_homogeneous_background B)
    (fun r hr=>(X.field r hr).hasDerivAt) L X.master
  exact ⟨α,β,⟨X,BF,tip,ρc,ρuv,C1,K1,J1⟩⟩

#print axioms ActualStaticForcedSolution.actual_static_metric_assemble
end AdS4CFT3.Scalar.Thermal.Homogeneous
