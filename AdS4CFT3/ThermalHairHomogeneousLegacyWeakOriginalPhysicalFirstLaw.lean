import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalMovingCharge
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalMovingBFResponse
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingProfilePath
import AdS4CFT3.ThermalHairHomogeneousNonlinearPhysicalFirstLaw

/-! # Actual original nonlinear mixed first law at genuinely first-order parameter regularity

The original moving compact branch needs no joint C² in the
nonlinear parameter and radius. Its actual ordinary first
variation, charge, canonical BF pair, finite energy cutoff
and moving horizon give the true ordinary physical mixed
energy first law under explicit regularity of the UV profiles
and the moving simple horizon. This removes the stronger
joint-C² hypothesis from the previous original-family result.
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

theorem actual_weak_original_nonlinear_physical_first_law
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>qBFMetricBlack m x.1 x.2) (t,R))
    (zeroH:∀ᶠ s in 𝓝 t,qBFMetricBlack m s (rH s)=0)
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
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  obtain ⟨J,H,V,E0,Ed⟩:=C.actual_weak_original_nonlinear_renormalized_energy A W r0 r1
    QE.parameter QE.radial QE.rate E
  obtain ⟨a0,b0,J',H',a1,b1⟩:=C.actual_weak_original_nonlinear_moving_BF_response A W r0 r1 Dα.ofReal_comp
    BV.parameter NV.parameter zeroN BV.radial NV.radial BV.rate NV.rate Xeq Neq
  have jj:J'=J:=(H' _ (lt_add_one R)).symm.trans (H _ (lt_add_one R))
  rw [jj] at a1 b1
  have aR:α t=I.α:=Complex.ofReal_injective a0
  have Aeq:(δα:ℂ)=C.staticMetric.boundary.alpha W.a J:=Dα.ofReal_comp.unique a1
  have Ed':HasDerivAt QE.terminal ((J:ℂ)/(γ:ℂ)-(I.β:ℂ)*(δα:ℂ)) t:=by
    rw [Aeq]
    exact Ed
  have J0:=C.actual_weak_original_moving_horizon_charge A W H V r0 r1 tip zeroH
  have Jc:(J:ℂ)=((C.J.k*R*δR/2:ℝ):ℂ):=congrArg (fun x:ℝ=>(x:ℂ)) J0
  have law:=physical_nonlinear_mixed_energy_first_law (vol:=vol) (κ:=κ) I.γpos.ne' GN Ed' aR Dα Jc
  have Ebase:physicalNonlinearMixedEnergy γ vol G κ QE.terminal α t=
      (γ*staticThermalEnergyScale vol G)*(I.energy+κ*I.α^2/2):=by
    unfold physicalNonlinearMixedEnergy PhysicalMovingProfilePath.terminal
    rw [E0,aR,←Complex.ofReal_add,Complex.ofReal_re]
  exact ⟨Ebase,law,physical_area_entropy_path_jet r0 r1,J,J0,Aeq,b1⟩

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_weak_original_nonlinear_physical_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
