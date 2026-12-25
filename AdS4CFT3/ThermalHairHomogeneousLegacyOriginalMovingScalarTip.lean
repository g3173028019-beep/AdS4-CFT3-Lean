import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalTangent
import AdS4CFT3.ThermalHairHomogeneousStaticMovingHorizonDifferentialLimit

/-! # Genuine co-moving scalar horizon datum of the original real family

The original regular Eulerian scalar parameter derivative w tends
to a, and the true original radial gradient tends to p_H. For
actual joint C¹ through the old horizon these are its ordinary
parameter and radial derivatives there. Its genuine moving
horizon value is φ_H and its ordinary derivative is a+p_H δR.
Together with the same original moving charge J=kRδR/2, this
identifies the actual physical horizon coordinates of the static
response, not an independently prescribed perturbation vector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem LegacyQuarticPhysicalInputs.actual_original_moving_scalar_tip
    {R γ lam μ t h:ℝ} {m χ φ:QBFArealChart→ℝ}
    (I:LegacyQuarticPhysicalInputs R γ lam μ t h m χ φ)
    {mom:QBFArealChart→ℝ}
    (A:QBFArealEquilibria R γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h) m χ φ mom)
    (W:LegacyQuarticRegularParameterTangent R t χ φ)
    {rH:ℝ→ℝ} {δR:ℝ} (r0:rH t=R) (r1:HasDerivAt rH δR t)
    (tip:ContDiffAt ℝ 1 φ (t,R)):
    φ (t,rH t)=I.H.φH∧
    HasDerivAt (fun s=>φ (s,rH s)) (W.a+I.H.pH*δR) t:=by
  have V:ContinuousAt (qBFFamilySlice φ t) R:=tip.continuousAt.comp
    (continuous_const.continuousAt.prodMk continuous_id.continuousAt)
  have v0:=tendsto_nhds_unique (V.tendsto.mono_left nhdsWithin_le_nhds) I.H.scalarTip
  have F:Tendsto (fun r=>deriv (fun s=>φ (s,r)) t) (𝓝[>]R) (𝓝 W.a):=by
    have L:Tendsto (qBFParamPartial φ t) (𝓝[>]R) (𝓝 (qBFParamPartial φ t R)):=
      W.scalarCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [W.scalarTip] at L
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (qBFparam_slice_jet ((A.scalarSmooth r hr).differentiableAt (by norm_num))).deriv.symm
  have D:=moving_horizon_derivative_from_partial_limits r0 r1 tip F I.H.gradientTip
  refine ⟨?_,D.congr_deriv ?_⟩
  · rw [r0]
    exact v0
  · rw [smul_eq_mul,mul_comm δR]

#print axioms LegacyQuarticPhysicalInputs.actual_original_moving_scalar_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
