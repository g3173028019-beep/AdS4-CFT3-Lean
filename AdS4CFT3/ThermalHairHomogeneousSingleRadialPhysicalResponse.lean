import AdS4CFT3.ThermalHairHomogeneousLegacyRadialConstantFamily
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse

/-! # A genuine single radial saddle has the full canonical physical response

All original patchwise differentiability and radial nonlinear equations
suffice. The constant-family construction is used solely to reuse
the exact geometric endpoint assembly, not to claim an actual nonlinear
family of nearby saddles or a physical branch derivative. The original
radial horizon mass, positive lapse, finite scalar normal and genuine
BF-renormalized energy inputs express precisely the same functions of
r. The canonical homogeneous ingoing and independent static thermal
basis therefore exist on a single physical saddle.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

abbrev RadialQuarticPhysicalInputs (R γ lam μ h:ℝ) (m χ φ:ℝ→ℝ):=
  LegacyQuarticPhysicalInputs R γ lam μ 0 h
    (radialConstantFamily m) (radialConstantFamily χ) (radialConstantFamily φ)

def radialQuarticProblem (R γ lam μ h:ℝ) (m χ φ:ℝ→ℝ):PhysicalWeylProblem:=
  legacyQuarticProblem R γ lam μ 0 h (radialConstantFamily m) (radialConstantFamily χ) (radialConstantFamily φ)

theorem radialQuarticProblem_profiles (R γ lam μ h:ℝ) (m χ φ:ℝ→ℝ):
    let P:=radialQuarticProblem R γ lam μ h m χ φ
    P.d=legacyRadialLapse χ∧P.s=legacyArealSpeed (legacyRadialLapse χ) (legacyRadialBlackening m)∧
    P.p=deriv φ∧P.b=qBFQuarticForce h ∘ φ∧P.M=qBFQuarticCurvature h ∘ φ∧
    P.Z=legacyArealRedshift γ (legacyRadialLapse χ) (legacyRadialBlackening m) (deriv φ) (qBFPotential h ∘ φ):=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem LegacyRadialQuarticEquilibrium.actual_single_radial_canonical_response
    {R γ lam μ h:ℝ} {m χ φ:ℝ→ℝ}
    (A:LegacyRadialQuarticEquilibrium R γ h m χ φ)
    (I:RadialQuarticPhysicalInputs R γ lam μ h m χ φ):
    Nonempty (LegacyQuarticCanonicalResponse I):=
  I.actual_canonical_response_exists (A.constant_family_equilibrium 0)

#print axioms radialQuarticProblem_profiles
#print axioms LegacyRadialQuarticEquilibrium.actual_single_radial_canonical_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
