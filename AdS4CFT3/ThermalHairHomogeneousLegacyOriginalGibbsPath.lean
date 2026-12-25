import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalSourcePath
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalPhysicalFirstLaw
import AdS4CFT3.ThermalHairHomogeneousNonlinearLegendreFirstLaw

/-! # Ordinary Gibbs first law of the original nonlinear real quartic saddle

All of the path variables here refer to the same original
real Einstein--scalar family. In particular, the genuine
physical temperature is evaluated at the moving horizon;
the mixed source is the ordinary boundary α/β trace, and
the energy is the ordinary finite cutoff limit. Combining
their exact derivatives gives the ordinary normalized
Gibbs response in the canonical static response matrix.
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
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
include C A W

theorem actual_original_nonlinear_Gibbs_first_law
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>qBFMetricBlack m x.1 x.2) (t,R))
    (zeroH:∀ᶠ s in 𝓝 t,qBFMetricBlack m s (rH s)=0)
    (K:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>legacyOriginalGravity m χ x.1 x.2) (t,R))
    {α:ℝ→ℝ} {δα:ℝ} (Dα:HasDerivAt α δα t)
    (QE BV NV:PhysicalMovingProfilePath t)
    (zeroN:∀ᶠ s in 𝓝 t,NV.terminal s=0)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalComplexEnergyCutoff μ γ m φ s r=QE.path s (movingPhysicalCompactCoordinate rH s r))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=(α s:ℂ)*dynBFLog μ r+BV.path s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      dynBFLog μ r*(legacyOriginalBFNormal φ s r-(α s:ℂ))=NV.path s (movingPhysicalCompactCoordinate rH s r))
    {vol G κ:ℝ} (GN:G≠0):
    let N:=γ*staticThermalEnergyScale vol G
    let Ephys:=physicalNonlinearMixedEnergy γ vol G κ QE.terminal α
    let T:=legacyOriginalTemperaturePath m χ rH
    let S:=physicalAreaEntropy vol G rH
    let j:=legacyOriginalMixedSourcePath κ α BV
    let J:=C.J.k*R*δR/2
    let dT:=(C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re
    let dj:=(C.staticMetric.boundary.source κ W.a J).re
    HasDerivAt (physicalMixedGibbsEnergy N Ephys T S j α)
      (-(vol*R^2/(4*G))*dT-N*I.α*dj) t:=by
  obtain ⟨a0,a1,T0,j0,HT,HJ⟩:=C.actual_original_nonlinear_source_path_jet A W r0 r1 tip zeroH K Dα
    BV NV zeroN Xeq Neq κ
  obtain ⟨E0,HE,HS,_⟩:=C.actual_original_nonlinear_physical_first_law A W r0 r1 tip zeroH Dα
    QE BV NV zeroN E Xeq Neq (vol:=vol) (κ:=κ) GN
  dsimp only
  rw [←T0,←j0] at HE
  have D:=physical_mixed_Gibbs_path_first_law HE HT HS HJ Dα
  rw [a0] at D
  unfold physicalAreaEntropy at D
  rw [r0] at D
  exact D

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_Gibbs_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
