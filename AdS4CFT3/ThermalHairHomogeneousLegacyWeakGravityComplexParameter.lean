import AdS4CFT3.ThermalHairHomogeneousLegacyWeakGravityJets

/-! # The actual original complexified gravity profile and its two ordinary first jets

The canonical fixed-coordinate gravity variation is the
ordinary derivative of D F_r of the same real first-order
family. Its radial companion is the genuine derivative
of the static background gravity, reaching its true
finite value at the regular horizon. Complexification is
only a real-linear readout convention, not an extra family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ mom)
include C A

theorem actual_weak_gravity_complex_parameter_jet
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)
    {r:ℝ} (hr:R<r) (N:∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r):
    HasDerivAt (fun s=>(legacyOriginalGravity m χ s r:ℂ))
      (actualStaticGravityVariation (legacyQuarticProblem R γ lam μ t h m χ φ) J
        (realLift (legacyUniformVariation φ t)) (fun x:ℝ=> -(legacyUniformVariation χ t x:ℂ)) r) t:=by
  apply (A.gravity_parameter_jet hr N).ofReal_comp.congr_deriv
  exact C.actual_weak_gravity_variation_match A current hr

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_gravity_complex_parameter_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
