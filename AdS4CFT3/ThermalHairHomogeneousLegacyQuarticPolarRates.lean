import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticMetricSecondRates
import AdS4CFT3.ThermalHairPolarUVRealInputs

/-! # Actual first-radius polar geometric rates of the original quartic family

Strong BF value and normal limits imply rφ→0 and r²p→0 even
in the logarithmically sourced branch. The genuine second
metric rates yield all three first-radius rates in the
actual polar UV chart. The weighted force bound follows
from the exact quartic force and strong BF scalar decay.
Thus no separate geometric UV envelope enters the actual
positive-harmonic spectral construction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.Window
open scoped Topology

theorem second_radius_rate_to_first {f:ℝ→ℝ} {a:ℝ}
    (H:Tendsto (fun r=>r^2*f r) atTop (𝓝 a)):
    Tendsto (fun r=>r*f r) atTop (𝓝 0):=by
  have L:=H.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [rp.ne']

theorem BF_weighted_quartic_force {φ:ℝ→ℝ} {h:ℝ}
    (H:Tendsto (fun r=>r^(3/8:ℝ)*(r*φ r)) atTop (𝓝 0)):
    Tendsto (fun r=>r^(3/8:ℝ)*(r*quarticPrime h (φ r))) atTop (𝓝 0):=by
  have P:=scaled_decay_unweighted H
  have F:Tendsto φ atTop (𝓝 0):=remove_radius P
  have E:=H.mul (((F.pow 2).const_mul h).const_add (-(9/4:ℝ)))
  simp only [zero_pow (by norm_num:2≠0),mul_zero,add_zero,zero_mul] at E
  apply E.congr'
  filter_upwards with r
  unfold quarticPrime
  ring

namespace LegacyQuarticPhysicalInputs
variable {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
include I A

theorem actual_polar_rates:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    GeometricRates P.d P.s P.Z (qBFFamilySlice φ t) P.p:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  obtain ⟨X,N⟩:=strong_BF_amplitude_rates I.scalePos I.valueBF I.normalBF
  refine ⟨second_radius_rate_to_first (I.actual_lapse_second_rate A),
    second_radius_rate_to_first (I.actual_speed_second_rate A),?_,
    scaled_decay_unweighted X,?_⟩
  · have E: Tendsto (fun r=>P.Z r-2*r) atTop (𝓝 0):=remove_radius (I.actual_redshift_second_rate A)
    apply E.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
    rfl
  · apply (scaled_decay_unweighted N).congr'
    filter_upwards with r
    change r^2*P.p r=r*(r*P.p r)
    ring

omit A in
theorem actual_polar_weighted_force:
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0):=by
  obtain ⟨X,_⟩:=strong_BF_amplitude_rates I.scalePos I.valueBF I.normalBF
  exact BF_weighted_quartic_force (h:=h) X

end LegacyQuarticPhysicalInputs

#print axioms LegacyQuarticPhysicalInputs.actual_polar_rates
#print axioms LegacyQuarticPhysicalInputs.actual_polar_weighted_force
end AdS4CFT3.Scalar.Thermal.Homogeneous
