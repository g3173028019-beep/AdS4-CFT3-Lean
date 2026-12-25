import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalGravityPartialLimits

/-! # Genuine ordinary Hawking temperature derivative on the original real nonlinear family

The physical temperature along the original moving horizon is
K(s,R(s))/(4π). The old real areal mass/lapse chart supplies its
ordinary fixed-radius partial derivative; the actual physical
geometry gives the true finite radial partial limit. With a
genuine joint C¹ gravity tip extension, the ordinary moving
temperature derivative therefore equals the true canonical
static matrix evaluated on the very same original charge and
scalar tip. The ordinary base temperature and moving charge
are identified as well; no fixed-radius substitution is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyOriginalTemperaturePath (m χ:QBFArealChart→ℝ) (rH:ℝ→ℝ) (s:ℝ):ℝ:=
  legacyOriginalGravity m χ s (rH s)/(4*Real.pi)

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
include C A W

theorem actual_original_nonlinear_temperature_derivative
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)
    (V:ActualStaticMetricSolution (legacyQuarticProblem R γ lam μ t h m χ φ)
      W.a J (C.staticMetric.boundary.alpha W.a J) (C.staticMetric.boundary.beta W.a J)
      W.uH (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ)))
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>qBFMetricBlack m x.1 x.2) (t,R))
    (zero:∀ᶠ s in 𝓝 t,qBFMetricBlack m s (rH s)=0)
    (K:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>legacyOriginalGravity m χ x.1 x.2) (t,R)):
    J=C.J.k*R*δR/2∧legacyOriginalTemperaturePath m χ rH t=staticHawkingTemperature C.J.k∧
    HasDerivAt (legacyOriginalTemperaturePath m χ rH)
      (C.staticMetric.temperature C.J.k I.H.dH (γ*R*I.H.pH^2) I.H.pH W.a J).re t:=by
  have J0:=C.actual_original_moving_horizon_charge A W current V r0 r1 tip zero
  have ratio:2*(J:ℂ)/((C.J.k:ℂ)*(R:ℂ))=(δR:ℂ):=by
    rw [J0]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr A.radius.ne',Complex.ofReal_ne_zero.mpr C.horizon.gravity.ne'] <;> ring
  have F:=C.actual_original_gravity_parameter_tip A W current V
  have N:=C.actual_original_gravity_radial_tip
  have D:=moving_horizon_temperature_jet_from_partial_limits r0 r1 K F N
  have F0:=V.actual_fixed_coordinate_gravity_variation_tip C.background C.horizon
  have N0:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    (actual_gravity_profile_radial_slope_tip C.background C.horizon)
  have L:=(F0.add (N0.mul_const (δR:ℂ))).div_const (4*(Real.pi:ℂ))
  have M0:=C.staticMetric.actual_temperature_trace C.J C.background C.horizon V
  rw [show 2*(J:ℂ)/((C.J.k:ℂ)*((legacyQuarticProblem R γ lam μ t h m χ φ).R:ℂ))=(δR:ℂ) from ratio] at M0
  have e:=congrArg Complex.re (tendsto_nhds_unique L M0)
  rw [show (legacyQuarticProblem R γ lam μ t h m χ φ).R=R from rfl,
    show (legacyQuarticProblem R γ lam μ t h m χ φ).g=γ from rfl] at e
  rw [show 4*(Real.pi:ℂ)=((4*Real.pi:ℝ):ℂ) by push_cast <;> rfl] at e
  simp only [Complex.div_ofReal_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero] at e
  refine ⟨J0,?_,D.congr_deriv ?_⟩
  · unfold legacyOriginalTemperaturePath staticHawkingTemperature
    rw [r0,C.actual_original_gravity_tip_value K]
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
    convert e using 1 <;> ring

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_nonlinear_temperature_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
