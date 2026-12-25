import AdS4CFT3.ThermalHairHomogeneousMovingCompactHorizonProfile
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalMovingCharge

/-! # True original moving-horizon charge from a compact Banach first jet alone

The nonlinear blackening vanishes at the compact horizon
u=1. Its actual fixed-radius derivative has the canonical
tip −2J/(R D_H). The genuine compact profile derivative has
zero horizon value; the moving-coordinate term contributes
exactly −δR times the physical background radial derivative
k/D_H. Equality of the two actual ordinary limits gives
J=kR δR/2 without needing a joint C¹ extension of the
nonconstant areal chart through the moving horizon.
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

theorem actual_weak_original_compact_horizon_charge
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)
    (V:ActualStaticMetricSolution (legacyQuarticProblem R γ lam μ t h m χ φ)
      W.a J (C.staticMetric.boundary.alpha W.a J) (C.staticMetric.boundary.beta W.a J)
      W.uH (realLift (legacyUniformVariation φ t)) (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ)))
    {rH:ℝ→ℝ} {δR b:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t) (B:R<b)
    {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    (QD:HasDerivAt Q Q1 t)
    (zero:∀ᶠ s in 𝓝 t,Q s physicalCompactHorizon=0)
    (H:∀r∈Ioo R b,∀ᶠ s in 𝓝 t,(qBFMetricBlack m s r:ℂ)=Q s (movingPhysicalCompactCoordinate rH s r))
    (smooth:∀r∈Ioo R b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t))
      (physicalArealCompactCoordinate (rH t) r)):
    J=C.J.k*R*δR/2:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let f:=fun r:ℝ=> -2*(legacyUniformVariation m t r:ℂ)/(r:ℂ)
  let v:=realLift (legacyUniformVariation φ t)
  let F:=fun s r:ℝ=>(qBFMetricBlack m s r:ℂ)
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have F0:=M.actual_charge_from_legacy C.background current
  have Fr:=actual_static_arbitrary_blackening_eq_rebuilt C.background F0
  have L:=actual_static_blackening_variation_tip C.background C.horizon V.scalar
  have Lf:Tendsto f (𝓝[>]R) (𝓝 (-2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ)))):=by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (Fr hr).symm
  have Dlim:Tendsto (fun r=>deriv (fun s=>F s r) t) (𝓝[>]R)
      (𝓝 (-2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ)))):=by
    apply Lf.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have d:HasDerivAt (fun s=>F s r) (f r) t:=by
      apply (A.black_parameter hr).ofReal_comp.congr_deriv
      unfold f
      push_cast
      ring
    exact d.deriv.symm
  have Rder:=actual_background_blackening_derivative_tip C.background C.horizon
  rw [legacy_quartic_blackening_speed_lapse_eq R γ lam μ t h m χ φ] at Rder
  have N:Tendsto (deriv (F t)) (𝓝[>]R) (𝓝 ((C.J.k/I.H.dH:ℝ):ℂ)):=by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp Rder).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have d: DifferentiableAt ℝ (qBFMetricBlack m t) r:=by
      exact (((hasDerivAt_id' r).fun_pow 2).sub_const 1).differentiableAt.fun_sub
        (((A.massJet.fixed_radial_jet hr).const_mul 2).fun_div differentiableAt_id (A.radius.trans hr).ne')
    exact d.hasDerivAt.ofReal_comp.deriv.symm
  have q0:Q1 physicalCompactHorizon=0:=
    (fixed_BF_profile_evaluation_jet QD _).unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq zero)
  have NH:Tendsto (deriv (F t)) (𝓝[>]rH t) (𝓝 ((C.J.k/I.H.dH:ℝ):ℂ)):=by rw [r0];exact N
  have O:=moving_compact_horizon_parameter_limit (R:=rH) (F:=F) r1 (r0.symm ▸ A.radius)
    (r0.symm ▸ B) QD (by simpa only [r0] using H) (by simpa only [r0] using smooth) NH
  rw [r0,q0,zero_sub] at O
  have e:=congrArg Complex.re (tendsto_nhds_unique Dlim O)
  have ne:(((R*I.H.dH:ℝ):ℂ))≠0:=Complex.ofReal_ne_zero.mpr (mul_ne_zero A.radius.ne' I.H.lapsePos.ne')
  rw [show -2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ))=((-2*J/(R*I.H.dH):ℝ):ℂ) by push_cast;ring] at e
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  field_simp [A.radius.ne',I.H.lapsePos.ne'] at e
  linarith

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_original_compact_horizon_charge
end AdS4CFT3.Scalar.Thermal.Homogeneous
