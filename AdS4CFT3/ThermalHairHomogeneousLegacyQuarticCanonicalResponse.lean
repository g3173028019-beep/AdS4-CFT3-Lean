import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPhysicalInputs
import AdS4CFT3.ThermalHairHomogeneousPhysicalOpticalClock
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix

/-! # Canonical homogeneous response of the original physical quartic family

The original equilibrium and physical horizon/UV endpoint inputs now
construct one canonical ingoing Jost family on the entire closed
Laplace half-plane, the full static metric basis, and the optical
time normalized to zero at the AdS boundary. No independent Weyl
geometry, optical clock, or pair of static modes needs to be assumed.
The nonstatic and thermal static sectors are kept distinct.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyQuarticCanonicalResponse {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ) where
  τ : ℝ→ℝ
  J : ActualHomogeneousJostData (legacyQuarticProblem R γ lam μ t h m χ φ) τ
  k : J.k=legacyHorizonGravity R γ h I.H.dH I.H.φH
  horizon : let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    HorizonLimits R J.k I.H.dH I.H.pH I.H.p1H (γ*R*I.H.pH^2)
      (qBFQuarticForce h I.H.φH) (qBFQuarticCurvature h I.H.φH) P.d P.s P.p P.b P.M
  background : WeylBackground (legacyQuarticProblem R γ lam μ t h m χ φ)
  opticalBoundary : Tendsto τ atTop (𝓝 0)
  opticalHorizon : Tendsto τ (𝓝[>]R) atBot
  staticMetric : StaticMetricBasis (legacyQuarticProblem R γ lam μ t h m χ φ)

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
  (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
  {mom:QBFArealChart→ℝ}
  (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

theorem actual_canonical_response_exists:Nonempty (LegacyQuarticCanonicalResponse I):=by
  let E:=I.ends A
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have B:=I.actual_background A
  have T:HorizonLimits P.R E.k E.d₀ E.p₀ E.p₁ E.l E.B₀ E.U₀ P.d P.s P.p P.b P.M:=E.horizon
  obtain ⟨τ,J,K,L,H⟩:=actual_boundary_normalized_Jost_data B T
  have TJ:HorizonLimits P.R J.k E.d₀ E.p₀ E.p₁ E.l E.B₀ E.U₀ P.d P.s P.p P.b P.M:=by
    rw [K]
    exact T
  obtain ⟨M⟩:=J.actual_static_metric_basis_exists B TJ
  exact ⟨⟨τ,J,K,TJ,B,L,H,M⟩⟩

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_canonical_response_exists
end AdS4CFT3.Scalar.Thermal.Homogeneous
