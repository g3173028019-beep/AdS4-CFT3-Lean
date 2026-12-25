import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalNonlinearEnergyResponse
import AdS4CFT3.ThermalHairHomogeneousActualFamilyHorizonCharge

/-! # Original real nonlinear moving-horizon charge, with the same actual Jacobi tangent

The old real areal blackening F=r²−1−2m/r has the actual
finite fixed-radius parameter derivative −2 δm/r. Through the
original conserved real Jacobi charge and actual static metric
reconstruction this tends to −2J/(R D_H). Its true radial
derivative is k/D_H, as follows from the same physical speed
and gravity profiles. If the actual original blackening extends
jointly C¹ at the old horizon, differentiation of the moving
zero F(t,R(t))=0 gives J=kR δR/2 for the same original real
charge used in the actual energy and BF response. The proof
does not need a second complex nonlinear chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem legacy_quartic_blackening_speed_lapse_eq
    (R γ lam μ t h:ℝ) (m χ φ:QBFArealChart→ℝ):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    (fun r=>P.s r/P.d r)=qBFMetricBlack m t:=by
  funext r
  unfold legacyQuarticProblem legacyActualWeylProblem legacyArealSpeed
  dsimp only
  have D:qBFMetricLapse χ t r≠0:=Real.exp_ne_zero _
  field_simp [D]

namespace LegacyQuarticCanonicalResponse
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    {I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ}
    (C:LegacyQuarticCanonicalResponse I)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)

include C A W
theorem actual_original_moving_horizon_charge
    {J:ℝ}
    (current:∀r>R,qBFJacobiCurrent γ (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)
    (V:ActualStaticMetricSolution (legacyQuarticProblem R γ lam μ t h m χ φ)
      W.a J (C.staticMetric.boundary.alpha W.a J) (C.staticMetric.boundary.beta W.a J)
      W.uH (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ)))
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 (fun x:ℝ×ℝ=>qBFMetricBlack m x.1 x.2) (t,R))
    (zero:∀ᶠ s in 𝓝 t,qBFMetricBlack m s (rH s)=0):
    J=C.J.k*R*δR/2:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let f:=fun r:ℝ=> -2*(qBFParamPartial m t r:ℂ)/(r:ℂ)
  let v:=realLift (qBFParamPartial φ t)
  have M:=legacyActualWeylProblem_match R γ lam μ t (qBFPotential h) (qBFQuarticForce h)
    (qBFQuarticCurvature h) m χ φ
  have F0:=M.actual_charge_from_legacy C.background current
  have F:=actual_static_arbitrary_blackening_eq_rebuilt C.background F0
  have L:=actual_static_blackening_variation_tip C.background C.horizon V.scalar
  have Lf:Tendsto f (𝓝[>]R) (𝓝 (-2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ)))):=by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (F hr).symm
  have E:=Complex.continuous_re.continuousAt.tendsto.comp Lf
  have N:Tendsto (fun r=>deriv (fun s=>qBFMetricBlack m s r) t) (𝓝[>]R)
      (𝓝 (-2*J/(R*I.H.dH))) := by
    have e:(-2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ))).re= -2*J/(R*I.H.dH):=by
      rw [show -2*(J:ℂ)/((R:ℂ)*(I.H.dH:ℂ))=((-2*J/(R*I.H.dH):ℝ):ℂ) by push_cast;ring]
      rfl
    rw [e] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [(qBFMetricBlack_param ((A.massSmooth r hr).differentiableAt (by norm_num))).deriv]
    change (-2*(qBFParamPartial m t r:ℂ)/(r:ℂ)).re=_
    rw [show -2*(qBFParamPartial m t r:ℂ)/(r:ℂ)=((-2*qBFParamPartial m t r/r:ℝ):ℂ) by push_cast;ring,
      Complex.ofReal_re]
    ring
  have Rder:=actual_background_blackening_derivative_tip C.background C.horizon
  rw [legacy_quartic_blackening_speed_lapse_eq R γ lam μ t h m χ φ] at Rder
  have Z:=moving_horizon_derivative_from_partial_limits r0 r1 tip N Rder
  have eq:=Z.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq zero)
  rw [smul_eq_mul] at eq
  field_simp [A.radius.ne',I.H.lapsePos.ne'] at eq
  linarith

end LegacyQuarticCanonicalResponse

#print axioms LegacyQuarticCanonicalResponse.actual_original_moving_horizon_charge
end AdS4CFT3.Scalar.Thermal.Homogeneous
