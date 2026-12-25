import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalBlackeningMixedJet
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalMovingCharge

/-! # Original real nonlinear Hawking gravity and its ordinary parameter derivative

The actual original nonlinear real profile is K(s,r)=D(s,r)F_r(s,r).
Its ordinary fixed-radius derivative is D δF_r+Kρ, with the
true original δF=−2δm/r and ρ=−δχ. The original mixed radial
jet and original lapse derivative give this identity directly.
On the same actual canonical physical geometry, K(t,r) is the
true computed gravity profile and its parameter jet is exactly
the true static physical gravity perturbation of the same
original conserved Jacobi charge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyOriginalGravity (m χ:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  qBFMetricLapse χ t r*deriv (qBFMetricBlack m t) r

def legacyOriginalBlackVariation (m:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  -2*qBFParamPartial m t r/r

def legacyOriginalGravityParameterReadout (m χ:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  qBFMetricLapse χ t r*deriv (legacyOriginalBlackVariation m t) r-
    legacyOriginalGravity m χ t r*qBFParamPartial χ t r

theorem legacy_original_gravity_parameter_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>legacyOriginalGravity m χ s r)
      (legacyOriginalGravityParameterReadout m χ t r) t:=by
  have D:=qBFMetricLapse_param ((A.lapseSmooth r hr).differentiableAt (by norm_num))
  have F:=legacy_original_blackening_mixed_jet A hr
  apply (D.fun_mul F).congr_deriv
  unfold legacyOriginalGravityParameterReadout legacyOriginalGravity legacyOriginalBlackVariation
  ring

theorem legacy_original_black_variation_diff
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (legacyOriginalBlackVariation m t) r:=by
  unfold legacyOriginalBlackVariation
  exact (((qBFpartial_r_of_s_jet (A.massSmooth r hr)).differentiableAt.const_mul (-2:ℝ)).div
    differentiableAt_id (A.radius.trans hr).ne')

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include C

theorem actual_original_gravity_profile_match:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    EqOn (legacyOriginalGravity m χ t) (actualGravityProfile P) (Ioi R):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  change EqOn (legacyOriginalGravity m χ t) (actualGravityProfile P) (Ioi R)
  intro r hr
  rw [actualGravityProfile_eq_physical_normal C.background hr]
  rw [legacy_quartic_blackening_speed_lapse_eq R γ lam μ t h m χ φ]
  rfl

include A in
theorem actual_original_gravity_variation_match
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    EqOn (realLift (legacyOriginalGravityParameterReadout m χ t))
      (actualStaticGravityVariation P J (realLift (qBFParamPartial φ t))
        (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))) (Ioi R):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let f:ℝ→ℂ:=realLift (legacyOriginalBlackVariation m t)
  let v:=realLift (qBFParamPartial φ t)
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have F0:=M.actual_charge_from_legacy C.background current
  have F:=actual_static_arbitrary_blackening_eq_rebuilt C.background F0
  change EqOn (realLift (legacyOriginalGravityParameterReadout m χ t))
    (actualStaticGravityVariation P J v (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))) (Ioi R)
  intro r hr
  have Fn:f=ᶠ[𝓝 r] actualStaticBlackeningVariation P J v:=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have e:=F hx
    unfold f legacyOriginalBlackVariation realLift
    push_cast
    exact e
  have df:deriv (actualStaticBlackeningVariation P J v) r=
    ((deriv (legacyOriginalBlackVariation m t) r:ℝ):ℂ):=
    Fn.deriv_eq.symm.trans (legacy_original_black_variation_diff A hr).hasDerivAt.ofReal_comp.deriv
  have K:legacyOriginalGravity m χ t r=actualGravityProfile P r:=C.actual_original_gravity_profile_match hr
  unfold actualStaticGravityVariation realLift legacyOriginalGravityParameterReadout
  rw [df,K]
  push_cast
  change (P.d r:ℂ)*_-(actualGravityProfile P r:ℂ)*(qBFParamPartial χ t r:ℂ)=_
  ring

end LegacyQuarticCanonicalResponse

#print axioms legacy_original_gravity_parameter_jet
#print axioms LegacyQuarticCanonicalResponse.actual_original_gravity_variation_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
