import AdS4CFT3.ThermalHairHomogeneousLegacyOriginalBFParameterJets
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactBFProfile

/-! # Base BF source and response of a genuine moving compact original family

The actual original real BF value and normal, with their true
radial partial at the original parameter, agree with the genuine
original physical optical background readouts. If a nonlinear
compact profile represents these at the actual moving compact radius,
its UV source and response at the base point must be precisely
the true already constructed original physical BF coefficients.
This identifies the base data, not just their variations.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem LegacyQuarticPhysicalInputs.actual_original_BF_base_readouts
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {r:ℝ} (hr:R<r):
    let P:=legacyQuarticProblem R γ lam μ t h m χ φ
    let v:=realLift (qBFFamilySlice φ t)
    homogeneousBFValue (masterField v) r=legacyOriginalBFValue φ t r∧
    homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (realLift P.p)) r=
      legacyOriginalBFNormal φ t r:=by
  let P:=legacyQuarticProblem R γ lam μ t h m χ φ
  let v:=realLift (qBFFamilySlice φ t)
  obtain ⟨x,n⟩:=actual_homogeneous_BF_readout (A.radius.trans hr)
    ((I.ends A).horizon.speed r hr).ne' v (realLift P.p)
  change homogeneousBFValue (masterField v) r=legacyOriginalBFValue φ t r∧
    homogeneousBFNormal P.s (masterField v) (masterOpticalNormal (realLift P.s) v (realLift P.p)) r=
      legacyOriginalBFNormal φ t r
  rw [x,n]
  have p:P.p r=qBFRadPartial φ t r:=(qBFrad_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).deriv
  refine ⟨rfl,?_⟩
  unfold legacyOriginalBFNormal realLift
  rw [p]
  rfl

theorem LegacyQuarticPhysicalInputs.actual_original_moving_BF_base_pair
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    {rH:ℝ→ℝ} (r0:rH t=R)
    {α:ℝ→ℂ} {B C:ℝ→C(PhysicalCompactInterval,ℂ)}
    (zero:∀ᶠ s in 𝓝 t,C s physicalCompactUV=0)
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,
      legacyOriginalBFValue φ s r=α s*dynBFLog μ r+B s (movingPhysicalCompactCoordinate rH s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,dynBFLog μ r*(legacyOriginalBFNormal φ s r-α s)=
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
  have Nlim:Tendsto (fun r=>dynBFLog μ r*(legacyOriginalBFNormal φ t r-α t)) atTop (𝓝 0):=by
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
      rw [(I.actual_original_BF_base_readouts A hr).1]
      rfl
    · apply Nlim.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      rw [(I.actual_original_BF_base_readouts A hr).2]
      rfl
  exact homogeneous_strong_BF_pair_unique I.scalePos BF (I.actual_background_strong_physical_BF A)

#print axioms LegacyQuarticPhysicalInputs.actual_original_moving_BF_base_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
