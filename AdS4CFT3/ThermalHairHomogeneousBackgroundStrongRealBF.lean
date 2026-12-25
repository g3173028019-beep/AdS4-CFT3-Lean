import AdS4CFT3.ThermalHairHomogeneousBackgroundBFCoefficientLimits
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFNormalRate
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFSqrtReal

/-! # The original nonlinear quartic physical endpoints imply the full strong real BF trace

The original assumptions include the finite log-subtracted scalar
value and finite scaled scalar normal. The actual nonlinear KG
equation and exact metric second rates derived from those endpoints
improve the normal to the logarithmically weighted strong trace.
This removes the independent strong-background-BF-normal hypothesis
from the physical static energy variation on the original geometry.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

theorem actual_background_strong_real_BF:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let φ0:=qBFFamilySlice φ t
    Tendsto (fun r=>backgroundBFValue φ0 r-I.α*Real.log (r/μ)) atTop (𝓝 I.β)∧
      Tendsto (fun r=>Real.log (r/μ)*(backgroundBFNormal φ0 P.p r-I.α)) atTop (𝓝 0):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let φ0:=qBFFamilySlice φ t
  let X:=backgroundBFValue φ0
  let N:=backgroundBFNormal φ0 P.p
  have Xlim:Tendsto (fun r=>X r-I.α*Real.log (r/μ)) atTop (𝓝 I.β):=by
    apply I.valueBF.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [show X r=scaledValue φ0 r from background_BF_sqrt_value_eq hr φ0]
  have Nlim:Tendsto N atTop (𝓝 I.α):=by
    apply I.normalBF.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (background_BF_sqrt_normal_eq hr φ0 P.p).symm
  have X0:Tendsto (fun r=>X r/r) atTop (𝓝 0):=by
    simpa only [Real.rpow_one] using finite_log_trace_small_power I.scalePos zero_lt_one Xlim
  obtain ⟨DA,DC⟩:=I.actual_background_BF_coefficients A
  have G:=actual_real_constraint_first_jets (legacy_actual_Weyl_background_constraint_geometry A I.blackPos lam μ)
  have J:∀r>R,HasDerivAt N ((backgroundBFDrift P r*(N r-(3/2)*X r)+
      backgroundBFMassCorrection P h φ0 r*X r)/r) r:=by
    intro r hr
    have V:HasDerivAt φ0 (P.p r) r:=
      (qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).differentiableAt.hasDerivAt
    exact actual_background_BF_normal_jet G (A.radius.trans hr) hr
      ((I.ends A).horizon.speed r hr).ne' V rfl
  exact ⟨Xlim,BF_normal_logarithmic_rate I.scalePos (BF_normal_radial_rate X0 Nlim DA DC J)⟩

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_background_strong_real_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
