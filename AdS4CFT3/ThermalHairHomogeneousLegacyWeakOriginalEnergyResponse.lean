import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalEnergyJet
import AdS4CFT3.ThermalHairHomogeneousLegacyUniformPhysicalResponse
import AdS4CFT3.ThermalHairHomogeneousActualStaticRenEnergy
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactProfile

/-! # Ordinary original renormalized energy derivative for a genuine first-order family

The actual nonlinear weak-family derivative is the ordinary
fixed-radius derivative, not a mixed Fréchet derivative
postulated by C² regularity. Its regular scalar/lapse
endpoints determine the actual canonical response. The
literal original physical cutoff energy derivative and
genuine differentiable moving UV energy profile then give
the same actual normalized energy differential as with
the stronger joint-C² chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyWeakRegularTangent (R t:ℝ) (χ φ:QBFArealChart→ℝ) where
  a : ℝ
  uH : ℝ
  scalarCont : Continuous (legacyUniformVariation φ t)
  scalarTip : legacyUniformVariation φ t R=a
  scalarNormal : Tendsto (deriv (legacyUniformVariation φ t)) (𝓝[>]R) (𝓝 uH)
  lapseCont : Continuous (legacyUniformVariation χ t)
  lapseUV : Tendsto (legacyUniformVariation χ t) atTop (𝓝 0)

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_weak_original_parameter_response:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∃J:ℝ,
      (∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
        (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)∧
      ActualStaticMetricSolution P W.a J (C.staticMetric.boundary.alpha W.a J)
        (C.staticMetric.boundary.beta W.a J) W.uH (realLift (legacyUniformVariation φ t))
        (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ))∧
      EqOn (fun r:ℝ=> -2*(legacyUniformVariation m t r:ℂ)/(r:ℂ))
        (actualStaticBlackeningVariation P J (realLift (legacyUniformVariation φ t))) (Ioi R)∧
      Tendsto (fun r=>(actualStaticGravityVariation P J (realLift (legacyUniformVariation φ t))
        (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ)) r+
          ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*(J:ℂ)/((C.J.k:ℂ)*(R:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]R) (𝓝 (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J)):=by
  exact actual_legacy_uniform_nonlinear_family_response C.J C.background C.staticMetric C.horizon A
    (legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ) W.scalarCont W.scalarTip W.scalarNormal W.lapseCont W.lapseUV

theorem actual_weak_original_nonlinear_renormalized_energy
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
          (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)∧
      ActualStaticMetricSolution P W.a J (C.staticMetric.boundary.alpha W.a J)
        (C.staticMetric.boundary.beta W.a J) W.uH
        (realLift (legacyUniformVariation φ t)) (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ))∧
      Q t physicalCompactUV=(I.energy:ℂ)∧
      HasDerivAt (fun s=>Q s physicalCompactUV)
        ((J:ℂ)/(γ:ℂ)-(I.β:ℂ)*C.staticMetric.boundary.alpha W.a J) t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (legacyUniformVariation φ t)
  let f:=fun r:ℝ=> -2*(legacyUniformVariation m t r:ℂ)/(r:ℂ)
  obtain ⟨J,J0,V,_,_⟩:=C.actual_weak_original_parameter_response A W
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have current:∀r>R,staticArealCharge γ (realLift P.d) (realLift P.s) (realLift P.p) f v r=J:=
    M.actual_charge_from_legacy C.background J0
  have L:=actual_static_renormalized_energy_variation_limit C.background (A.actual_weak_background_strong_BF I) V.BF current
  have Rp:0<rH t:=r0.symm ▸ A.radius
  obtain ⟨Dq,Q0,Qd⟩:=physical_moving_compact_energy_profile_variation r1 Rp QD smooth rate E
  have Dlim:Tendsto (actualStaticCutoffEnergyVariation P (realLift (qBFFamilySlice φ t)) f v)
      atTop (𝓝 (Q1 physicalCompactUV)):=by
    apply Qd.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (legacy_weak_original_energy_cutoff_jet (lam:=lam) (μ:=μ) A hr).deriv
  have E0:Tendsto (legacyOriginalComplexEnergyCutoff μ γ m φ t) atTop (𝓝 (I.energy:ℂ)):=by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp I.energyUV).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    exact (legacy_original_energy_cutoff_real_eq μ γ t rp m φ).symm
  exact ⟨J,J0,V,tendsto_nhds_unique Q0 E0,Dq.congr_deriv (tendsto_nhds_unique Dlim L)⟩

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_original_nonlinear_renormalized_energy
end AdS4CFT3.Scalar.Thermal.Homogeneous
