import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalEnergyResponse
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactHorizonCharge
import AdS4CFT3.ThermalHairHomogeneousLocalMovingHorizonProfile
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath
import AdS4CFT3.ThermalHairHomogeneousNonlinearPhysicalFirstLaw

/-! # Actual ordinary mixed first law with a truly local moving blackening profile

The compact horizon blackening carries only actual local
moving-neighborhood first-order data. No artificial
smoothness or UV rate of its extension to u=0 is needed.
The canonical scalar readout and the actual moving horizon
charge fix the actual ordinary renormalized energy
variation, giving the physical mixed first law for this
same genuine nonlinear path.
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

theorem actual_local_weak_physical_energy_from_alpha
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (QH:LocalMovingHorizonProfile t rH (fun s r=>(qBFMetricBlack m s r:ℂ)))
    (zeroH:∀ᶠ s in 𝓝 t,QH.terminal s=0)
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
  have B:R<QH.outer:=by rw [←r0];exact QH.nonempty
  have Hrepr:∀r∈Ioo R QH.outer,∀ᶠ s in 𝓝 t,(qBFMetricBlack m s r:ℂ)=
      QH.path s (movingPhysicalCompactCoordinate rH s r):=by
    rw [←r0]
    exact QH.fixed_radius_representation r1.continuousAt
  have smooth:∀r∈Ioo R QH.outer,DifferentiableAt ℝ (frozenPhysicalCompactProfile (QH.path t))
      (physicalArealCompactCoordinate (rH t) r):=by rw [←r0];exact QH.smooth
  have J0:=C.actual_weak_original_compact_horizon_charge A W H V r0 r1 B QH.parameter zeroH Hrepr smooth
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

#print axioms LegacyQuarticCanonicalResponse.actual_local_weak_physical_energy_from_alpha
end AdS4CFT3.Scalar.Thermal.Homogeneous
