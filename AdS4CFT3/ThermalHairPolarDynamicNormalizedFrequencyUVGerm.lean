import AdS4CFT3.ThermalHairPolarDynamicNormalizedFrequencyCenter
import AdS4CFT3.ThermalHairPolarDynamicStaticUVPhysicalReadouts
import AdS4CFT3.ThermalHairPolarDynamicActualPolynomialRay

/-!
# The actual normalized horizon-to-UV source germ is available at any frequency center

The same true physical exterior polynomial ray and
genuine strong BF / metric-source limits used at the
static center apply to every analytic normalized
advanced horizon center in the closed growing half-plane.
The actual original exterior constraint is propagated
for each nonstatic neighboring frequency. This is
the ordinary-radius part of the parameterized global
physical incoming construction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window FiniteTransfer Frequency UniformBoundary UVScale
open scoped Topology

theorem actual_normalized_horizon_UV_frequency_germ
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ}
    {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (E:∀a>R,RealExterior a d s Z φ p g)
    (Zn:∀r>R,Z r≠0) (F:GeometricRates d s Z φ p) (lp:0<l)
    {μ:ℝ} (mp:0<μ) {z₀:ℂ} (zp:0≤z₀.re) (C V:ℂ):
    ∃K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀,
      let H:=E K.center K.centerInterior.1
      let w:=fun z:ℂ=>H.chart.solution γ l z (K.sample z)
      let y:=H.propagated γ l K.sample
      let m:=terminal (angularTrace y)
      let α:=terminal (slopeTrace y)
      let β:=scalePart μ y
      AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
      (∀z:ℂ,w z K.center=K.sample z)∧
      (∀ᶠ z:ℂ in 𝓝 z₀,
        Tendsto (fun r=>w z r 2) atTop (𝓝 (m z)) ∧
        BFPacket (dynBFLog μ) dynBFWeight (realLift s) (w z) (α z) (β z) ∧
        (z≠0→OnShell K.center (realLift d) (realLift s) (realLift Z) (realLift p)
          (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ l z (w z))):=by
  obtain ⟨K⟩:=actual_frequency_horizon_center_certificate (τ:=τ) T G lp zp C V
  let H:=E K.center K.centerInterior.1
  have A:=H.actual_analytic_BF_and_metric_source F γ l K.sampleAnalytic mp
  refine ⟨K,A.1,A.2.1,A.2.2.1,(fun z=>(H.chart.cauchy γ l z (K.sample z)).1),?_⟩
  filter_upwards [A.2.2.2,K.originalConstraint] with z a c
  exact ⟨a.1,a.2,fun zn=>H.actual_onShell_from_constrained_center G K.centerInterior.1 Zn zn (K.sample z) (c zn)⟩

#print axioms actual_normalized_horizon_UV_frequency_germ
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
