import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalGravityJets

/-! # True partial limits of the same original real gravity profile

At the original parameter, the original real K=D F′ tends to k.
Its radial derivative tends to 2D_H/R²−2k l by actual Einstein
equations; its true ordinary fixed-radius parameter derivative
is the real part of the original static gravity variation and
has the corresponding genuine finite tip. These are used together
with actual C¹ of the moving-horizon chart to differentiate the
physical Hawking temperature on the original real family.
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
include C

theorem actual_original_gravity_tip:
    Tendsto (legacyOriginalGravity m χ t) (𝓝[>]R) (𝓝 C.J.k):=by
  apply (actual_gravity_profile_tip C.background C.horizon).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (C.actual_original_gravity_profile_match hr).symm

theorem actual_original_gravity_radial_tip:
    Tendsto (deriv (legacyOriginalGravity m χ t)) (𝓝[>]R)
      (𝓝 (2*I.H.dH/R^2-2*C.J.k*(γ*R*I.H.pH^2))):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  apply (actual_gravity_profile_radial_slope_tip C.background C.horizon).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have E:legacyOriginalGravity m χ t=ᶠ[𝓝 r] actualGravityProfile P:=by
    filter_upwards [Ioi_mem_nhds (show R<r from hr)] with x hx using C.actual_original_gravity_profile_match hx
  exact E.deriv_eq.symm

theorem actual_original_gravity_tip_value
    (K:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>legacyOriginalGravity m χ x.1 x.2) (t,R)):
    legacyOriginalGravity m χ t R=C.J.k:=by
  have U:ContinuousAt (fun r:ℝ=>(t,r)) R:=continuous_const.continuousAt.prodMk continuous_id.continuousAt
  have L:ContinuousAt (legacyOriginalGravity m χ t) R:=K.continuousAt.comp U
  exact tendsto_nhds_unique (L.tendsto.mono_left nhdsWithin_le_nhds) C.actual_original_gravity_tip

include A W in
theorem actual_original_gravity_parameter_tip
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)
    (V:ActualStaticMetricSolution (legacyQuarticProblem R γ lam μ t h m χ φ)
      W.a J (C.staticMetric.boundary.alpha W.a J) (C.staticMetric.boundary.beta W.a J)
      W.uH (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))):
    let fH:= -2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ))
    Tendsto (fun r=>deriv (fun s=>legacyOriginalGravity m χ s r) t) (𝓝[>]R)
      (𝓝 (((I.H.dH:ℂ)*(-fH/(R:ℂ)-fH*(γ*R*I.H.pH^2:ℝ)-
        2*(γ:ℂ)*(R:ℂ)*(qBFQuarticForce h I.H.φH:ℂ)*(W.a:ℂ))+
        (C.J.k:ℂ)*(-(qBFParamPartial χ t R:ℂ))).re)):=by
  have F:=V.actual_fixed_coordinate_gravity_variation_tip C.background C.horizon
  have L:=Complex.continuous_re.continuousAt.tendsto.comp F
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(legacy_original_gravity_parameter_jet A hr).deriv]
  have E:=C.actual_original_gravity_variation_match A current hr
  change (actualStaticGravityVariation _ J (realLift (qBFParamPartial φ t))
    (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ)) r).re=legacyOriginalGravityParameterReadout m χ t r
  rw [←E]
  rfl

end LegacyQuarticCanonicalResponse
#print axioms LegacyQuarticCanonicalResponse.actual_original_gravity_parameter_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
