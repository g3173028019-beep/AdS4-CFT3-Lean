import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalGeometry
import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryHorizonLimits

/-!
# The actual original quartic horizon data construct the full regular horizon packet

Use the actual mass horizon condition m_H=R(R²−1)/2,
positive normalized lapse, finite scalar and first two
radial scalar jets, and the physical nonextremality
k=D_H(3R−1/R−2γR V(φ_H))>0 of the original real
static family. Its blackening vanishes and actual
speed normal tends to this k by the true original
Einstein equation. The previously proved horizon
completion derives S/(r−R)→k and the density slope
l=γR p_H²; all exterior smoothness and matter
potential/hessian limits follow from actual
geometry and the original quartic potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def legacyHorizonGravity (R γ h dH φH:ℝ):ℝ:=
  dH*(3*R-1/R-2*γ*R*qBFPotential h φH)

structure LegacyQuarticHorizonData (R γ t h:ℝ) (m χ φ:QBFArealChart→ℝ) where
  dH : ℝ
  φH : ℝ
  pH : ℝ
  p1H : ℝ
  lapsePos : 0<dH
  gravityPos : 0<legacyHorizonGravity R γ h dH φH
  massTip : Tendsto (qBFFamilySlice m t) (𝓝[>]R) (𝓝 (R*(R^2-1)/2))
  lapseTip : Tendsto (qBFMetricLapse χ t) (𝓝[>]R) (𝓝 dH)
  scalarTip : Tendsto (qBFFamilySlice φ t) (𝓝[>]R) (𝓝 φH)
  gradientTip : Tendsto (deriv (qBFFamilySlice φ t)) (𝓝[>]R) (𝓝 pH)
  gradientNormal : Tendsto (deriv (deriv (qBFFamilySlice φ t))) (𝓝[>]R) (𝓝 p1H)

theorem legacy_mass_tip_blackening_zero {R t:ℝ} {m:QBFArealChart→ℝ} (Rp:0<R)
    (M:Tendsto (qBFFamilySlice m t) (𝓝[>]R) (𝓝 (R*(R^2-1)/2))):
    Tendsto (qBFMetricBlack m t) (𝓝[>]R) (𝓝 0):=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have E:=((I.pow 2).sub_const 1).sub ((M.const_mul 2).div I Rp.ne')
  rw [show R^2-1-2*(R*(R^2-1)/2)/R=0 by field_simp [Rp.ne'] <;> ring] at E
  exact E.congr' (Eventually.of_forall (fun _=>rfl))

namespace LegacyQuarticHorizonData
variable {R γ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:LegacyQuarticHorizonData R γ t h m χ φ)
include H

theorem speedTip (Rp:0<R):
    Tendsto (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t)) (𝓝[>]R) (𝓝 0):=by
  have L:=H.lapseTip.mul (legacy_mass_tip_blackening_zero Rp H.massTip)
  rw [mul_zero] at L
  exact L.congr' (Eventually.of_forall fun _=>rfl)

theorem speedNormal {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom):
    Tendsto (deriv (legacyArealSpeed (qBFMetricLapse χ t) (qBFMetricBlack m t))) (𝓝[>]R)
      (𝓝 (legacyHorizonGravity R γ h H.dH H.φH)):=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have V:Continuous (qBFPotential h):=by unfold qBFPotential; fun_prop
  have V0:=V.continuousAt.tendsto.comp H.scalarTip
  have inv:Tendsto (fun r:ℝ=>1/r) (𝓝[>]R) (𝓝 (1/R)):=by
    simpa only [one_div] using I.inv₀ A.radius.ne'
  have drive:=((I.const_mul 3).sub inv).sub ((I.mul V0).const_mul (2*γ))
  have S0:=H.speedTip A.radius
  have L:=(H.lapseTip.mul drive).sub (S0.div I A.radius.ne')
  simp only [zero_div,sub_zero] at L
  rw [show H.dH*(3*R-1/R-2*γ*(R*qBFPotential h H.φH))=legacyHorizonGravity R γ h H.dH H.φH by unfold legacyHorizonGravity; ring] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(legacy_areal_speed_radial_jet A hr).deriv]
  unfold legacyArealDrive
  simp only [Function.comp_def,Pi.div_apply,qBFFamilySlice]
  ring

theorem actual_legacy_HorizonLimits
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (Fpos:∀r>R,0<qBFMetricBlack m t r) (lam μ:ℝ):
    let P:=legacyActualWeylProblem R γ lam μ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ
    HorizonLimits R (legacyHorizonGravity R γ h H.dH H.φH) H.dH H.pH H.p1H
      (γ*R*H.pH^2) (qBFQuarticForce h H.φH) (qBFQuarticCurvature h H.φH) P.d P.s P.p P.b P.M:=by
  let P:=legacyActualWeylProblem R γ lam μ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ
  have G:=legacy_actual_Weyl_background_constraint_geometry A Fpos lam μ
  have J:=actual_real_constraint_first_jets G
  have dp(r:ℝ)(hr:R<r):0<P.d r:=Real.exp_pos _
  have sp(r:ℝ)(hr:R<r):0<P.s r:=mul_pos (dp r hr) (Fpos r hr)
  have B:Continuous (qBFQuarticForce h):=by unfold qBFQuarticForce;fun_prop
  have M:Continuous (qBFQuarticCurvature h):=by unfold qBFQuarticCurvature;fun_prop
  have MC(r:ℝ)(hr:R<r):ContinuousAt P.M r:=
    M.continuousAt.comp (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).continuousAt
  exact actual_horizon_limits_from_regular_geometry J A.radius H.gravityPos H.lapsePos dp sp MC
    (H.speedTip A.radius) (H.speedNormal A) H.lapseTip H.gradientTip H.gradientNormal
    (B.continuousAt.tendsto.comp H.scalarTip) (M.continuousAt.tendsto.comp H.scalarTip)

end LegacyQuarticHorizonData

#print axioms LegacyQuarticHorizonData.actual_legacy_HorizonLimits
end AdS4CFT3.Scalar.Thermal.Homogeneous
