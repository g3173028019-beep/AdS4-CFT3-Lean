import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticPolarResponse
import AdS4CFT3.ThermalHairPolarDynamicConcreteCompactSpectrum

/-! # The original nonlinear family controls the complete compact polar growing spectra

The actual quartic equilibrium fixes the radial fields once. Its
original physical BF-renormalized energy and regular physical tip
give all positive-harmonic background certificates, normalized
ingoing source families, true geometric UV rates and the common
optical clock. The only independent angular input is the standard
positive compact harmonic finite-sublevel spectrum.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.Window
open Polar.Frequency Polar.Flux.DynamicChart.StaticFrequency

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include C A

theorem actual_compact_polar_growth_spectrum
    {ι:Type*} (K:CompactHarmonicSpectrum ι) (κ:ℝ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let Pᵢ:=fun i=>P.withHarmonic (K.eigenvalue i)
    {q : ι × ℂ | 0<q.2.re∧¬DirichletFree (Pᵢ q.1) q.2}.Finite ∧
    {q : ι × ℂ | 0<q.2.re∧RealRobinMode (Pᵢ q.1) κ q.2}.Finite ∧
    ∃ε:ℝ,0<ε∧∀i z,0<z.re→‖z‖<ε→
      DirichletFree (Pᵢ i) z∧¬RealRobinMode (Pᵢ i) κ z:=
  actual_complete_compact_positive_harmonic_spectrum K
    (g:=h) (φ:=qBFFamilySlice φ t) C.horizon C.background C.actual_clock_derivative
    (actual_scalar_radial_jet (lam:=lam) (μ:=μ) A) (I.actual_polar_rates A) κ I.actual_polar_weighted_force

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_compact_polar_growth_spectrum
end AdS4CFT3.Scalar.Thermal.Homogeneous
