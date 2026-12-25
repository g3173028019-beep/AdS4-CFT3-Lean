import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactEnergyAlpha
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalMovingBFResponse
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath
import AdS4CFT3.ThermalHairHomogeneousNonlinearPhysicalFirstLaw

/-! # Actual original nonlinear mixed first law entirely through first-order compact data

Both interior ordinary mixed derivative commutation and the
moving simple horizon charge now follow from genuine local
Banach first-order compact profiles. The true normalized
nonlinear energy derivative is therefore the original
mixed first law, without joint C² in the interior or a
joint C¹ extension through the moving areal horizon. Actual
UV profile variation, regular scalar/lapse endpoints and
positive nonextremal base geometry remain explicit.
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
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_compact_weak_original_physical_first_law
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    {b:ℝ} (B:R<b) (QH:PhysicalMovingProfilePath t)
    (zeroH:∀ᶠ s in 𝓝 t,QH.path s physicalCompactHorizon=0)
    (Hrepr:∀r∈Ioo R b,∀ᶠ s in 𝓝 t,(qBFMetricBlack m s r:ℂ)=
      QH.path s (movingPhysicalCompactCoordinate rH s r))
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t)
    (QE BV NV:PhysicalMovingProfilePath t)
    (zeroN:∀ᶠ s in 𝓝 t,NV.terminal s=0)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalComplexEnergyCutoff μ γ m φ s r=QE.path s (movingPhysicalCompactCoordinate rH s r))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+BV.path s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      dynBFLog μ r*(legacyWeakBFNormal φ s r-(α s:ℂ))=NV.path s (movingPhysicalCompactCoordinate rH s r))
    {vol G κ:ℝ} (GN:G≠0):
    let Ephys:=physicalNonlinearMixedEnergy γ vol G κ QE.terminal α
    Ephys t=(γ*staticThermalEnergyScale vol G)*(I.energy+κ*I.α^2/2)∧
    HasDerivAt Ephys
      (staticHawkingTemperature C.J.k*staticHorizonEntropyDerivative vol G R δR+
        (γ*staticThermalEnergyScale vol G)*(κ*I.α-I.β)*δα) t∧
      HasDerivAt (physicalAreaEntropy vol G rH) (staticHorizonEntropyDerivative vol G R δR) t∧
      ∃J:ℝ,J=C.J.k*R*δR/2∧
        (δα:ℂ)=C.staticMetric.boundary.alpha W.a J∧
        HasDerivAt BV.terminal (C.staticMetric.boundary.beta W.a J) t:=by
  obtain ⟨J,H,V,_,_⟩:=C.actual_weak_original_parameter_response A W
  obtain ⟨a0,b0,J',H',a1,b1⟩:=C.actual_weak_original_nonlinear_moving_BF_response A W r0 r1 Dα.ofReal_comp
    BV.parameter NV.parameter zeroN BV.radial NV.radial BV.rate NV.rate Xeq Neq
  have jj:J'=J:=(H' _ (lt_add_one R)).symm.trans (H _ (lt_add_one R))
  rw [jj] at a1 b1
  have hs:∀r∈Ioo R b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (QH.path t))
      (physicalArealCompactCoordinate (rH t) r):=by
    intro r hr
    apply QH.radial
    rw [r0]
    exact physicalArealCompact_mem A.radius hr.1
  have J0:=C.actual_weak_original_compact_horizon_charge A W H V r0 r1 B QH.parameter zeroH Hrepr hs
  have aR:α t=I.α:=Complex.ofReal_injective a0
  have Aeq:(δα:ℂ)=C.staticMetric.boundary.alpha W.a J:=Dα.ofReal_comp.unique a1
  have Aeq':(δα:ℂ)=C.staticMetric.boundary.alpha W.a (C.J.k*R*δR/2:ℝ):=by rwa [←J0]
  obtain ⟨E0,law,SD⟩:=C.actual_compact_weak_physical_energy_from_alpha A W r0 r1 B QH zeroH Hrepr
    Dα aR Aeq' QE E (vol:=vol) (κ:=κ) GN
  exact ⟨E0,law,SD,J,J0,Aeq,b1⟩

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_compact_weak_original_physical_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
