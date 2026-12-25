import AdS4CFT3.ThermalHairHomogeneousLegacyWeakBFReadouts
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactBFProfile

/-! # Actual BF base coefficients of an ordinary weak nonlinear family

The true ordinary radial BF normal, not a joint-chart
Fréchet derivative, identifies both physical background
BF endpoints. A moving compact profile representation
of the nonlinear source and response has exactly the
same original base α and β. This remains true for a
first-order parameter family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem LegacyUniformArealEquilibria.actual_weak_moving_BF_base_pair
    {R γ lam μ t h:ℝ} {m χ φ p:QBFArealChart→ℝ}
    (A:LegacyUniformArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) m χ φ p)
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {rH:ℝ→ℝ} (r0:rH t=R)
    {α:ℝ→ℂ} {B C:ℝ→C(PhysicalCompactInterval,ℂ)}
    (zero:∀ᶠ s in 𝓝 t,C s physicalCompactUV=0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=α s*dynBFLog μ r+B s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,dynBFLog μ r*(legacyWeakBFNormal φ s r-α s)=
      C s (movingPhysicalCompactCoordinate rH s r)):
    α t=(I.α:ℂ)∧B t physicalCompactUV=(I.β:ℂ):=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFFamilySlice φ t)
  have U:=movingPhysicalCompactCoordinate_UV (R:=rH) (t:=t) (r0.symm ▸ A.radius)
  have Xlim:Tendsto (fun r=>legacyOriginalBFValue φ t r-dynBFLog μ r*α t) atTop (𝓝 (B t physicalCompactUV)):=by
    apply ((B t).continuous.continuousAt.tendsto.comp U).congr'
    filter_upwards [Xeq] with r e
    rw [e.self_of_nhds]
    simp only [Function.comp_apply]
    ring
  have Nlim:Tendsto (fun r=>dynBFLog μ r*(legacyWeakBFNormal φ t r-α t)) atTop (𝓝 0):=by
    have L:=(C t).continuous.continuousAt.tendsto.comp U
    rw [zero.self_of_nhds] at L
    apply L.congr'
    filter_upwards [Neq] with r e
    exact e.self_of_nhds.symm
  have BF:HomogeneousBFTrace P.mu P.s (masterField v)
      (masterOpticalNormal (realLift P.s) v (realLift P.p)) (α t) (B t physicalCompactUV):=by
    constructor
    · apply Xlim.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [(A.actual_weak_BF_readouts I hr).1] <;> rfl
    · apply Nlim.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [(A.actual_weak_BF_readouts I hr).2.1] <;> rfl
  exact homogeneous_strong_BF_pair_unique I.scalePos BF (A.actual_weak_background_strong_BF I)

#print axioms LegacyUniformArealEquilibria.actual_weak_moving_BF_base_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
