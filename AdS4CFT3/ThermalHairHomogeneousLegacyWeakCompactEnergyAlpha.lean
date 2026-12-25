import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactHorizonCharge
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath
import AdS4CFT3.ThermalHairHomogeneousNonlinearPhysicalFirstLaw

/-! # Ordinary compact-horizon physical energy law from the canonical α derivative

Separate the compact blackening/energy endpoint proof from
the global BF profile module. Once the ordinary α derivative
is the actual canonical scalar readout, the genuine moving
compact horizon charge and finite moving UV energy profile
give the actual physical first law. The independently
proved weak BF profile response supplies precisely this α
derivative, with the same unique original charge.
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
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_compact_weak_physical_energy_from_alpha
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    {b:ℝ} (B:R<b) (QH:PhysicalMovingProfilePath t)
    (zeroH:∀ᶠ s in 𝓝 t,QH.path s physicalCompactHorizon=0)
    (Hrepr:∀r∈Ioo R b,∀ᶠ s in 𝓝 t,(qBFMetricBlack m s r:ℂ)=
      QH.path s (movingPhysicalCompactCoordinate rH s r))
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t) (a0:α t=I.α)
    (aD:(δα:ℂ)=C.staticMetric.boundary.alpha W.a (C.J.k*R*δR/2:ℝ))
    (QE:PhysicalMovingProfilePath t)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalComplexEnergyCutoff μ γ m φ s r=QE.path s (movingPhysicalCompactCoordinate rH s r))
    {vol G κ:ℝ} (GN:G≠0):
    let Ephys:=physicalNonlinearMixedEnergy γ vol G κ QE.terminal α
    Ephys t=(γ*staticThermalEnergyScale vol G)*(I.energy+κ*I.α^2/2)∧
    HasDerivAt Ephys
      (staticHawkingTemperature C.J.k*staticHorizonEntropyDerivative vol G R δR+
        (γ*staticThermalEnergyScale vol G)*(κ*I.α-I.β)*δα) t∧
      HasDerivAt (physicalAreaEntropy vol G rH) (staticHorizonEntropyDerivative vol G R δR) t:=by
  obtain ⟨J,H,V,E0,Ed⟩:=C.actual_weak_original_nonlinear_renormalized_energy A W r0 r1
    QE.parameter QE.radial QE.rate E
  have hs:∀r∈Ioo R b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (QH.path t))
      (physicalArealCompactCoordinate (rH t) r):=by
    intro r hr
    apply QH.radial
    rw [r0]
    exact physicalArealCompact_mem A.radius hr.1
  have J0:=C.actual_weak_original_compact_horizon_charge A W H V r0 r1 B QH.parameter zeroH Hrepr hs
  have Ed':HasDerivAt QE.terminal ((J:ℂ)/(γ:ℂ)-(I.β:ℂ)*(δα:ℂ)) t:=by
    rw [aD,←J0]
    exact Ed
  have Jc:(J:ℂ)=((C.J.k*R*δR/2:ℝ):ℂ):=congrArg (fun x:ℝ=>(x:ℂ)) J0
  have law:=physical_nonlinear_mixed_energy_first_law (vol:=vol) (κ:=κ) I.γpos.ne' GN Ed' a0 Dα Jc
  have Ebase:physicalNonlinearMixedEnergy γ vol G κ QE.terminal α t=
      (γ*staticThermalEnergyScale vol G)*(I.energy+κ*I.α^2/2):=by
    unfold physicalNonlinearMixedEnergy PhysicalMovingProfilePath.terminal
    rw [E0,a0,←Complex.ofReal_add,Complex.ofReal_re]
  exact ⟨Ebase,law,physical_area_entropy_path_jet r0 r1⟩

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_compact_weak_physical_energy_from_alpha
end AdS4CFT3.Scalar.Thermal.Homogeneous
