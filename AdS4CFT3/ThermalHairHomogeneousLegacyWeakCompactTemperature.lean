import AdS4CFT3.ThermalHairHomogeneousLegacyWeakGravityComplexLimits
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakGravityComplexParameter
import AdS4CFT3.ThermalHairHomogeneousLocalMovingHorizonProfile
import AdS4CFT3.ThermalHairHomogeneousLegacyWeakOriginalEnergyResponse

/-! # Genuine ordinary Hawking temperature of a weak moving compact family

The moving compact terminal of the true original gravity
K=D F_r is the physical near-horizon limit along the
nonconstant nonlinear family. Its ordinary parameter
derivative equals the canonical static thermal response:
the fixed-coordinate δK is joined to the actual radial
gravity slope times δR. The compact Banach first jet
proves this identity without a joint C¹ extension at
the moving areal horizon. The genuine moving charge
relation J=kR δR/2 is supplied by the independently
proved compact blackening horizon theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def compactHorizonHawkingTemperature {t:ℝ} {rH:ℝ→ℝ} {F:ℝ→ℝ→ℂ}
    (Q:LocalMovingHorizonProfile t rH F) (s:ℝ):ℝ:=(Q.terminal s).re/(4*Real.pi)

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyWeakRegularTangent R t χ φ)
include C A W

theorem actual_weak_compact_original_temperature_jet
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)
    (V:ActualStaticMetricSolution (legacyQuarticProblem R γ lam μ t h m χ φ)
      W.a J (C.staticMetric.boundary.alpha W.a J) (C.staticMetric.boundary.beta W.a J)
      W.uH (realLift (legacyUniformVariation φ t)) (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ)))
    (N:∀r>R,∀ᶠ s in 𝓝 t,DifferentiableAt ℝ (qBFFamilySlice m s) r)
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (J0:J=C.J.k*R*δR/2)
    (Q:LocalMovingHorizonProfile t rH (fun s r=>(legacyOriginalGravity m χ s r:ℂ))):
    compactHorizonHawkingTemperature Q t=staticHawkingTemperature C.J.k∧
    HasDerivAt (compactHorizonHawkingTemperature Q)
      (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re t:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let K:=fun s r:ℝ=>(legacyOriginalGravity m χ s r:ℂ)
  let v:=realLift (legacyUniformVariation φ t)
  let ρ:=fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ)
  let fH:ℂ:= -2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ))
  let gH:ℂ:=(I.H.dH:ℂ)*(-fH/(R:ℂ)-fH*(γ*R*I.H.pH^2:ℝ)-
    2*(γ:ℂ)*(R:ℂ)*(qBFQuarticForce h I.H.φH:ℂ)*(W.a:ℂ))+(C.J.k:ℂ)*ρ R
  let pH:ℂ:=((2*I.H.dH/R^2-2*C.J.k*(γ*R*I.H.pH^2):ℝ):ℂ)
  have G:Tendsto (actualStaticGravityVariation P J v ρ) (𝓝[>]R) (𝓝 gH):=
    V.actual_fixed_coordinate_gravity_variation_tip C.background C.horizon
  have KG:Tendsto (fun r=>deriv (fun s=>K s r) t) (𝓝[>]rH t) (𝓝 gH):=by
    rw [r0]
    apply G.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (C.actual_weak_gravity_complex_parameter_jet A current hr (N r hr)).deriv.symm
  have KR:Tendsto (deriv (K t)) (𝓝[>]rH t) (𝓝 pH):=by
    rw [r0]
    exact C.actual_weak_gravity_complex_radial_limit
  have Rp:0<rH t:=by rw [r0];exact A.radius
  have D:=Q.terminal_complex_derivative r1 Rp KR KG
  have Kbase:Tendsto (K t) (𝓝[>]rH t) (𝓝 (C.J.k:ℂ)):=by
    rw [r0]
    exact C.actual_weak_gravity_complex_base_limit
  have base:=Q.terminal_base_value r1.continuousAt Rp Kbase
  have ratio:2*(J:ℂ)/((C.J.k:ℂ)*(P.R:ℂ))=(δR:ℂ):=by
    change 2*(J:ℂ)/((C.J.k:ℂ)*(R:ℂ))=(δR:ℂ)
    rw [J0]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr A.radius.ne',Complex.ofReal_ne_zero.mpr C.horizon.gravity.ne'] <;> ring
  have N0:Tendsto (fun r=>((deriv (actualGravityProfile P) r:ℝ):ℂ)) (𝓝[>]R) (𝓝 pH):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_gravity_profile_radial_slope_tip C.background C.horizon)
  have L:=(G.add (N0.mul_const (δR:ℂ))).div_const (4*(Real.pi:ℂ))
  have M:=C.staticMetric.actual_temperature_trace C.J C.background C.horizon V
  rw [ratio] at M
  have eq:((gH+pH*(δR:ℂ))/(4*(Real.pi:ℂ)))=
      C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J:=tendsto_nhds_unique L M
  refine ⟨?_,?_⟩
  · unfold compactHorizonHawkingTemperature staticHawkingTemperature
    rw [base,Complex.ofReal_re]
  · have DD:HasDerivAt (compactHorizonHawkingTemperature Q)
        ((gH+δR • pH).re/(4*Real.pi)) t:=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t D).div_const (4*Real.pi)
    apply DD.congr_deriv
    have ee:=congrArg Complex.re eq
    rw [show 4*(Real.pi:ℂ)=((4*Real.pi:ℝ):ℂ) by push_cast <;> rfl] at ee
    rw [Complex.div_ofReal_re] at ee
    rw [Complex.real_smul,mul_comm (δR:ℂ)]
    exact ee

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_weak_compact_original_temperature_jet
end AdS4CFT3.Scalar.Thermal.Homogeneous
