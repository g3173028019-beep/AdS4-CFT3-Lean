import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalEnergyCutoffJet
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalTangent
import AdS4CFT3.ThermalHairHomogeneousBackgroundStrongPhysicalBF
import AdS4CFT3.ThermalHairHomogeneousActualStaticRenEnergy
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactProfile

/-! # Ordinary renormalized energy response of the original real quartic nonlinear family

Use the true original real parameter tangent returned by the
historical nonlinear on-shell theorem, the actual global
canonical static response of the same original geometry, and
the actual derived strong background BF pair. The literal original
renormalized energy cutoff is the physical cutoff functional.
A differentiable compact UV energy profile evaluated at the genuine
moving compact radial coordinate has the ordinary derivative of
this same cutoff. Hence its true renormalized energy derivative
equals J/γ−β_bg δα with exactly the physical BF matrix response
and original conserved real J. Its base value is the actual
original finite cutoff limit. No separate complex nonlinear
chart or fixed-compact-coordinate replacement is needed.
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
theorem actual_original_nonlinear_renormalized_energy
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    (QD:HasDerivAt Q Q1 t)
    (smooth:∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t)) u)
    (rate:Tendsto (fun u:ℝ=>u • deriv (frozenPhysicalCompactProfile (Q t)) u) (𝓝[>](0:ℝ)) (𝓝 0))
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalComplexEnergyCutoff μ γ m φ s r=Q s (movingPhysicalCompactCoordinate rH s r)):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∃J:ℝ,
      (∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
          (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)∧
      ActualStaticMetricSolution P W.a J (C.staticMetric.boundary.alpha W.a J)
        (C.staticMetric.boundary.beta W.a J) W.uH
        (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))∧
      Q t physicalCompactUV=(I.energy:ℂ)∧
      HasDerivAt (fun s=>Q s physicalCompactUV)
        ((J:ℂ)/(γ:ℂ)-(I.β:ℂ)*C.staticMetric.boundary.alpha W.a J) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFParamPartial φ t)
  let f:=fun r:ℝ=> -2*(qBFParamPartial m t r:ℂ)/(r:ℂ)
  obtain ⟨J,J0,V,_,_⟩:=C.actual_original_parameter_response A W
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have current:∀r>R,staticArealCharge γ (realLift P.d) (realLift P.s) (realLift P.p) f v r=J:=
    M.actual_charge_from_legacy C.background J0
  have L:=actual_static_renormalized_energy_variation_limit C.background
    (I.actual_background_strong_physical_BF A) V.BF current
  have Rp:0<rH t:=r0.symm ▸ A.radius
  obtain ⟨Dq,Q0,Qd⟩:=physical_moving_compact_energy_profile_variation r1 Rp QD smooth rate E
  have Dlim:Tendsto (actualStaticCutoffEnergyVariation P (realLift (qBFFamilySlice φ t)) f v)
      atTop (𝓝 (Q1 physicalCompactUV)):=by
    apply Qd.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (legacy_original_energy_cutoff_parameter_jet (lam:=lam) (μ:=μ) A hr).deriv
  have E0:Tendsto (legacyOriginalComplexEnergyCutoff μ γ m φ t) atTop (𝓝 (I.energy:ℂ)):=by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp I.energyUV).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    exact (legacy_original_energy_cutoff_real_eq μ γ t rp m φ).symm
  exact ⟨J,J0,V,tendsto_nhds_unique Q0 E0,Dq.congr_deriv (tendsto_nhds_unique Dlim L)⟩

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_renormalized_energy
end AdS4CFT3.Scalar.Thermal.Homogeneous
