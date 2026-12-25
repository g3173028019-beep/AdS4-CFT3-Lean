import AdS4CFT3.DiskQESAngularRadialQuadraticExactExistence
import AdS4CFT3.DiskQESAngularRadialAffineNormalizableCoefficient
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalTip

/-!
# Actual self-consistent non-affine radial UV and physical-tip coefficients
At the fixed point the state force really contains the
actual height. The nonlinear normalizable cubic UV
coefficient hence involves the actual height integral,
and the actual meridian tip coefficient depends on the
self-consistent axis height, not merely the external
source. Endpoint continuity is explicitly required only
for the strong axial coefficient, not the L² source
weak solution or the normalizable rim coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_quadratic_fixedpoint_source_actual_height {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t) {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    radialQuadraticSource F0 l v.1 t=F0 t+l*radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t:=by
  rw [V t T]
  rfl

theorem radial_quadratic_fixedpoint_actual_integrated_source {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t):
    let F:=radialQuadraticSource F0 l v.1
    (∫t in (0:ℝ)..1,F t)=(∫t in (0:ℝ)..1,F0 t)+l*(∫t in (0:ℝ)..1,radialAffinePrimitive eps F t) := by
  dsimp only
  let F:=radialQuadraticSource F0 l v.1
  have T:=radial_quadratic_feedback_affine_source S v
  have A:=radial_affine_source_interval_integrable (radial_quadratic_feedback_base_affine S)
  have B:IntervalIntegrable (radialAffinePrimitive eps F) volume 0 1:=
    (radial_affine_primitive_continuous T).continuousOn.intervalIntegrable
  calc
    (∫t in (0:ℝ)..1,F t) = ∫t in (0:ℝ)..1,F0 t+l*radialAffinePrimitive eps F t:=by
      apply intervalIntegral.integral_congr
      intro t Q
      rw [uIcc_of_le zero_le_one] at Q
      exact radial_quadratic_fixedpoint_source_actual_height S v V Q
    _=_:=by rw [intervalIntegral.integral_add A (B.const_mul l),intervalIntegral.integral_const_mul]

theorem actual_radial_quadratic_normalizable_coefficient {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
      radialClosedHeightExtension v.1 t):
    let F:=radialQuadraticSource F0 l v.1
    let J0:=-eps*((∫t in (0:ℝ)..1,F0 t)+l*(∫t in (0:ℝ)..1,radialAffinePrimitive eps F t))
    Tendsto (fun t=>deriv (radialAffinePrimitive eps F) t/t^2) (𝓝[>] (0:ℝ)) (𝓝 J0) ∧
      Tendsto (fun t=>radialAffinePrimitive eps F t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (J0/3)) := by
  have A:=radial_affine_normalizable_coefficient (radial_quadratic_feedback_affine_source S v)
  dsimp only at A ⊢
  rw [radial_quadratic_fixedpoint_actual_integrated_source S v V] at A
  exact A

theorem actual_radial_quadratic_axis_smooth_tip_coefficient {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
      radialClosedHeightExtension v.1 t) (C : ContinuousAt F0 1) (R : ℝ):
    let F:=radialQuadraticSource F0 l v.1
    let h:=radialAffinePrimitive eps F
    Tendsto (fun t=>(h t-h 1)/(rho t (log R+h t))^2) (𝓝[<] (1:ℝ))
      (𝓝 (eps*(F0 1+l*h 1)/(4*(exp (log R+h 1))^2))) := by
  dsimp only
  let F:=radialQuadraticSource F0 l v.1
  have C1:ContinuousAt F 1:=C.add ((continuous_const.mul (radial_closed_height_extension_continuous v.1)).continuousAt)
  have L:=radial_affine_actual_physical_tip_coefficient (radial_quadratic_feedback_affine_source S v) C1 R
  rw [radial_quadratic_fixedpoint_source_actual_height S v V (right_mem_Icc.mpr zero_le_one)] at L
  exact L

#print axioms actual_radial_quadratic_normalizable_coefficient
#print axioms actual_radial_quadratic_axis_smooth_tip_coefficient
end AdS4CFT3.DiskQES.Angular
