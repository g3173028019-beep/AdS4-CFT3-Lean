import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCanonicalBase
import AdS4CFT3.ThermalHairHomogeneousBackgroundStrongPhysicalBF
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalEnergyCutoffJet

/-! # Actual strong BF of the weak family's base and its first-order physical cutoff variation

The base strong BF pair follows from the same original
radial nonlinear equations, independently of parameter
regularity. The literal original physical energy cutoff
has its ordinary first variation from the actual mass and
scalar parameter derivatives, without requiring any joint
second derivative of the nonconstant family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem LegacyUniformArealEquilibria.actual_weak_background_strong_BF
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let v:=realLift (qBFFamilySlice φ t)
    HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (realLift P.p)) I.α I.β:=by
  have B:=A.actual_single_radial_equilibrium I.blackPos
  exact I.constant_base.actual_background_strong_physical_BF (B.constant_family_equilibrium t)

theorem legacy_weak_original_energy_cutoff_jet
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    {r:ℝ} (hr:R<r):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    HasDerivAt (fun s=>legacyOriginalComplexEnergyCutoff μ γ m φ s r)
      (actualStaticCutoffEnergyVariation P (realLift (qBFFamilySlice φ t))
        (fun r:ℝ=> -2*(legacyUniformVariation m t r:ℂ)/(r:ℂ)) (realLift (legacyUniformVariation φ t)) r) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  have F:HasDerivAt (fun s=>(qBFMetricBlack m s r:ℂ)) (-2*(legacyUniformVariation m t r:ℂ)/(r:ℂ)) t:=by
    apply (A.black_parameter hr).ofReal_comp.congr_deriv
    push_cast
    ring
  have V:HasDerivAt (fun s=>(φ (s,r):ℂ)) (legacyUniformVariation φ t r:ℂ) t:=
    (A.scalarJet.parameter_jet hr).ofReal_comp
  exact actual_static_cutoff_energy_tangent μ γ r F V

#print axioms LegacyUniformArealEquilibria.actual_weak_background_strong_BF
#print axioms legacy_weak_original_energy_cutoff_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
