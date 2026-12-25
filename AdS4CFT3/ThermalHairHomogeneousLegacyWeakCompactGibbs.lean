import AdS4CFT3.ThermalHairHomogeneousLegacyWeakCompactSourcePath
import AdS4CFT3.ThermalHairHomogeneousLocalWeakPhysicalEnergy
import AdS4CFT3.ThermalHairHomogeneousNonlinearLegendreFirstLaw

/-! # Genuine ordinary Gibbs first law of the weak moving compact original real family

The physical Gibbs energy uses the actual nonlinear finite
cutoff energy, true horizon entropy, true compact horizon
Hawking temperature and ordinary mixed BF source. Their
ordinary derivatives are the actual original static
canonical readouts obtained from the same nonlinear
first-order family. Thus dG=−S dT−Nα dj is a genuine
path differential, without joint C² interior or C¹
extension at the moving horizon.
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

theorem actual_weak_compact_nonlinear_Gibbs_first_law
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (QH:LocalMovingHorizonProfile t rH (fun s r=>(qBFMetricBlack m s r:ℂ)))
    (zeroH:∀ᶠ s in 𝓝 t,QH.terminal s=0)
    (QK:LocalMovingHorizonProfile t rH (fun s r=>(legacyOriginalGravity m χ s r:ℂ)))
    (near:∀r>R,∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r)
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
    let N:=γ*staticThermalEnergyScale vol G
    let Ephys:=physicalNonlinearMixedEnergy γ vol G κ QE.terminal α
    let T:=compactHorizonHawkingTemperature QK
    let S:=physicalAreaEntropy vol G rH
    let j:=legacyWeakCompactMixedSourcePath κ α BV
    let J:=C.J.k*R*δR/2
    let dT:=(C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re
    let dj:=(C.staticMetric.boundary.source κ W.a J).re
    HasDerivAt (physicalMixedGibbsEnergy N Ephys T S j α)
      (-(vol*R^2/(4*G))*dT-N*I.α*dj) t:=by
  obtain ⟨a0,a1,T0,j0,HT,HJ⟩:=C.actual_weak_compact_nonlinear_source_path_jet A W r0 r1 QH zeroH QK near
    Dα BV NV zeroN Xeq Neq κ
  obtain ⟨E0,HE,HS⟩:=C.actual_local_weak_physical_energy_from_alpha A W r0 r1 QH zeroH
    Dα a0 a1 QE E (vol:=vol) (κ:=κ) GN
  dsimp only
  rw [←T0,←j0] at HE
  have D:=physical_mixed_Gibbs_path_first_law HE HT HS HJ Dα
  rw [a0] at D
  unfold physicalAreaEntropy at D
  rw [r0] at D
  exact D

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_compact_nonlinear_Gibbs_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
