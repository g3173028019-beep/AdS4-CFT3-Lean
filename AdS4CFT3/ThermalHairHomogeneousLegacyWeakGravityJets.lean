import AdS4CFT3.ThermalHairHomogeneousLegacyWeakBlackeningMixedJet
import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalGravityJets

/-! # True ordinary gravity perturbation of the first-order original nonlinear chart

The ordinary original K=DF_r parameter derivative is
D δF_r+Kρ (ρ=−δχ), now from the weak mixed jet rather than
joint C². The canonical metric reconstruction of the same
original Jacobi charge identifies this actual nonlinear
derivative with the genuine physical static gravity
variation; no independent thermal perturbation is assigned.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyWeakGravityVariation (m χ:QBFArealChart→ℝ) (t r:ℝ):ℝ:=
  qBFMetricLapse χ t r*deriv (legacyWeakBlackVariation m t) r-
    legacyOriginalGravity m χ t r*legacyUniformVariation χ t r

theorem LegacyUniformArealEquilibria.gravity_parameter_jet
    {R γ t:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t V v1 v2 m χ φ mom) {r:ℝ} (hr:R<r)
    (N:∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r):
    HasDerivAt (fun s=>legacyOriginalGravity m χ s r) (legacyWeakGravityVariation m χ t r) t:=by
  have D:=A.lapse_parameter hr
  have F:=A.blackening_mixed_ordinary_jet hr N
  apply (D.fun_mul F).congr_deriv
  unfold legacyWeakGravityVariation legacyOriginalGravity
  ring

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ mom)
include C A

theorem actual_weak_gravity_variation_match
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    EqOn (realLift (legacyWeakGravityVariation m χ t))
      (actualStaticGravityVariation P J (realLift (legacyUniformVariation φ t))
        (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ))) (Ioi R):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let f:ℝ→ℂ:=realLift (legacyWeakBlackVariation m t)
  let v:=realLift (legacyUniformVariation φ t)
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have F0:=M.actual_charge_from_legacy C.background current
  have F:=actual_static_arbitrary_blackening_eq_rebuilt C.background F0
  change EqOn (realLift (legacyWeakGravityVariation m χ t))
    (actualStaticGravityVariation P J v (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ))) (Ioi R)
  intro r hr
  have Fn:f=ᶠ[𝓝 r] actualStaticBlackeningVariation P J v:=by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have e:=F hx
    unfold f legacyWeakBlackVariation realLift
    push_cast
    exact e
  have df:deriv (actualStaticBlackeningVariation P J v) r=
    ((deriv (legacyWeakBlackVariation m t) r:ℝ):ℂ):=
    Fn.deriv_eq.symm.trans (A.black_variation_radial hr).differentiableAt.hasDerivAt.ofReal_comp.deriv
  have K:legacyOriginalGravity m χ t r=actualGravityProfile P r:=C.actual_original_gravity_profile_match hr
  unfold actualStaticGravityVariation realLift legacyWeakGravityVariation
  rw [df,K]
  push_cast
  change (P.d r:ℂ)*_-(actualGravityProfile P r:ℂ)*(legacyUniformVariation χ t r:ℂ)=_
  ring

end LegacyQuarticCanonicalResponse

#print axioms LegacyUniformArealEquilibria.gravity_parameter_jet
#print axioms LegacyQuarticCanonicalResponse.actual_weak_gravity_variation_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
