import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse
import AdS4CFT3.ThermalHairHomogeneousLegacyNonlinearFamilyPhysicalResponse

/-! # The original nonlinear tangent and the constructed canonical thermal response coincide

For the same original family, original on-shell differentiation gives
the conserved charge and forced scalar Jacobi equation. The true
physical background and canonical response are constructed from the
original endpoints. With regular scalar tangent and normalized
lapse tangent, the very same original parameter derivative has the
actual static metric, strong BF pair, mass variation, and moving
horizon temperature readouts of that canonical matrix.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyQuarticRegularParameterTangent (R t:ℝ) (χ φ:QBFArealChart→ℝ) where
  a : ℝ
  uH : ℝ
  scalarCont : Continuous (qBFParamPartial φ t)
  scalarTip : qBFParamPartial φ t R=a
  scalarNormal : Tendsto (deriv (qBFParamPartial φ t)) (𝓝[>]R) (𝓝 uH)
  lapseCont : Continuous (qBFParamPartial χ t)
  lapseUV : Tendsto (qBFParamPartial χ t) atTop (𝓝 0)

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
include C A W

theorem actual_original_parameter_response:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    ∃J:ℝ,
      (∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
        (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)∧
      ActualStaticMetricSolution P W.a J (C.staticMetric.boundary.alpha W.a J)
        (C.staticMetric.boundary.beta W.a J) W.uH
        (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))∧
      EqOn (fun r:ℝ=> -2*(qBFParamPartial m t r:ℂ)/(r:ℂ))
        (actualStaticBlackeningVariation P J (realLift (qBFParamPartial φ t))) (Ioi R)∧
      Tendsto (fun r=>(actualStaticGravityVariation P J (realLift (qBFParamPartial φ t))
        (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ)) r+
          ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*(J:ℂ)/((C.J.k:ℂ)*(R:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]R) (𝓝 (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J)):=by
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  exact actual_legacy_nonlinear_family_response C.J C.background C.staticMetric C.horizon A M
    W.scalarCont W.scalarTip W.scalarNormal W.lapseCont W.lapseUV

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_parameter_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
