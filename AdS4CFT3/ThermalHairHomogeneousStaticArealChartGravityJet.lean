import AdS4CFT3.ThermalHairHomogeneousStaticArealChartMomentumJet
import AdS4CFT3.ThermalHairHomogeneousStaticMovingHorizonDifferentialLimit

/-!
# Actual nonlinear temperature-family jet in physical areal gauge

The actual radial gravity profile of a nonlinear
static family is K=D F_r. Its fixed-areal-radius
parameter derivative is precisely D f_r+K ρ for the
genuine Eulerian perturbations of that chart. If the
gravity profile extends jointly C¹ through its old
horizon, the finite exterior limits calculated in
the actual moving-tip perturbation determine the
ordinary moving-horizon derivative of the family.
The nonlinear family identification uses an actual
joint extension, not a formal interchange of a
radial limit and parameter differentiation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)

def actualGravityFamily (z:ℝ×ℝ):ℂ:=
  A.lapse z.1 z.2*deriv (A.blackening z.1) z.2
def actualGravityEulerianVariation (r:ℝ):ℂ:=
  A.d r*deriv A.fixedParamBlack r+A.actualGravityFamily (t,r)*A.fixedParamLapse r

theorem JointRegularChart.actual_gravity_family_jet
    (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun x=>A.actualGravityFamily (x,r)) (A.actualGravityEulerianVariation r) t:=by
  apply ((H.actual_lapseJet A G hr).fun_mul (H.actual_radialBlackJet A hr)).congr_deriv
  unfold actualGravityEulerianVariation actualGravityFamily d
  ring

theorem JointRegularChart.actual_gravity_parameter_limit
    (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {fixed:ℂ} (T:Tendsto A.actualGravityEulerianVariation (𝓝[>]R) (𝓝 fixed)):
    Tendsto (fun r=>deriv (fun x=>A.actualGravityFamily (x,r)) t) (𝓝[>]R) (𝓝 fixed):=by
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (H.actual_gravity_family_jet A G hr).deriv.symm

theorem JointRegularChart.actual_moving_gravity_family_derivative
    (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {rH:ℝ→ℝ} {δR:ℝ} {fixed radial:ℂ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (C:ContDiffAt ℝ 1 A.actualGravityFamily (t,R))
    (F:Tendsto A.actualGravityEulerianVariation (𝓝[>]R) (𝓝 fixed))
    (D:Tendsto (deriv (fun r=>A.actualGravityFamily (t,r))) (𝓝[>]R) (𝓝 radial)):
    HasDerivAt (fun x=>A.actualGravityFamily (x,rH x)) (fixed+δR • radial) t:=
  moving_horizon_derivative_from_partial_limits r0 r1 C (H.actual_gravity_parameter_limit A G F) D

theorem JointRegularChart.actual_temperature_family_derivative
    (H:A.JointRegularChart) (G:BackgroundJets R γ A.d A.s A.p A.b)
    {rH:ℝ→ℝ} {δR:ℝ} {fixed radial:ℂ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (C:ContDiffAt ℝ 1 A.actualGravityFamily (t,R))
    (F:Tendsto A.actualGravityEulerianVariation (𝓝[>]R) (𝓝 fixed))
    (D:Tendsto (deriv (fun r=>A.actualGravityFamily (t,r))) (𝓝[>]R) (𝓝 radial)):
    HasDerivAt (fun x=>A.actualGravityFamily (x,rH x)/(4*(Real.pi:ℂ)))
      ((fixed+δR • radial)/(4*(Real.pi:ℂ))) t:=
  (H.actual_moving_gravity_family_derivative A G r0 r1 C F D).div_const _

end StaticArealFamily

#print axioms StaticArealFamily.JointRegularChart.actual_temperature_family_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
