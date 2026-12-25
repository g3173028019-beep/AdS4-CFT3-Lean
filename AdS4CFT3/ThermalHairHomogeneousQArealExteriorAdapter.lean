import AdS4CFT3.ThermalQuotientHairExteriorData
import AdS4CFT3.ThermalHairHomogeneousLegacyRadialKGFlux
import AdS4CFT3.ThermalHairHomogeneousSingleRadialPhysicalResponse

/-! # Original named compact-BF areal ODE packet to the single radial physical response

The original QArealExterior expresses the real KG equation in
nondivergence form. The verified independent radial connector
gives the true divergence-form momentum and bootstrapped radial
regularity. The original blackening, lapse, potential and scalar
functions are identified directly, avoiding any assertion that the
actual nonconstant qHairPath has joint parameter C² regularity.

Integration status: the historical QArealExterior closure is not
currently present among cached OLeans. This small named adapter is
retained for the subsequent bounded original-name integration pass;
the independent new physical proof cores are separately checked.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real

theorem actual_radial_equilibrium_of_original_areal_exterior
    {R γ g:ℝ} {m χ φ:ℝ→ℝ} (A:QArealExterior g γ R m χ φ):
    LegacyRadialQuarticEquilibrium R γ g m χ φ:=by
  apply legacy_radial_equilibrium_from_nondivergence A.radius
    (fun r hr=>A.black r hr) A.scalar A.scalar₂
  · intro r hr
    exact A.mass r hr
  · intro r hr
    apply (A.lapse r hr).congr_deriv
    unfold qChiPrime legacyRadialChiJet
    ring
  · intro r hr
    have K:=A.kg r hr
    unfold qArealKGValue qBlackD qChiPrime qMassPrime qBlack qPotential qPotentialD at K
    unfold legacyRadialKGResidual legacyRadialBlackDerivative legacyRadialMassJet
      legacyRadialChiJet legacyRadialBlackening qBFQuarticForce qBFPotential
    convert K using 1 <;> ring

theorem actual_single_radial_response_of_original_areal_exterior
    {R γ lam μ g:ℝ} {m χ φ:ℝ→ℝ} (A:QArealExterior g γ R m χ φ)
    (I:RadialQuarticPhysicalInputs R γ lam μ g m χ φ):
    Nonempty (LegacyQuarticCanonicalResponse I):=
  (actual_radial_equilibrium_of_original_areal_exterior A).actual_single_radial_canonical_response I

#print axioms actual_single_radial_response_of_original_areal_exterior
end AdS4CFT3.Scalar.Thermal.Homogeneous
