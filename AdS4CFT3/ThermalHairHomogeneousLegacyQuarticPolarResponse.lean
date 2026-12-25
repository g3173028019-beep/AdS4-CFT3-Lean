import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPolarRates
import AdS4CFT3.ThermalHairPolarDynamicLocalCanonicalStaticPencil

/-! # Original quartic background constructs the true full polar response as well

For the same original nonlinear equilibrium, Hawking gravity and
boundary-normalized optical clock, use the actual original scalar
radial derivative and the derived geometric rates to construct both
normalized physical polar columns on Re z>0. Their genuine metric
source and response/stress readouts and strong BF α,β are analytic
by the previously checked full canonical column construction.
This is the nonexceptional positive-λ channel and is not the
homogeneous λ=0 scalar response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.Window
open Polar.Frequency Polar.Flux.DynamicChart.StaticFrequency

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)

theorem actual_clock_derivative:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∀r>R,HasDerivAt C.τ (1/P.s r) r:=by
  dsimp only
  intro r hr
  simpa only [one_div] using C.J.background.clock r hr

include A in
theorem actual_scalar_radial_jet:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∀r>R,HasDerivAt (qBFFamilySlice φ t) (P.p r) r:=by
  dsimp only
  intro r hr
  exact (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

def actual_polar_full_response:
    FullAnalyticIncomingSource (legacyQuarticProblem R γ lam μ t h m χ φ):=
  actual_global_analytic_full_physical_family
    (g:=h) (φ:=qBFFamilySlice φ t) C.horizon C.background C.actual_clock_derivative
    (actual_scalar_radial_jet (lam:=lam) (μ:=μ) A) (I.actual_polar_rates A)

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_polar_full_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
