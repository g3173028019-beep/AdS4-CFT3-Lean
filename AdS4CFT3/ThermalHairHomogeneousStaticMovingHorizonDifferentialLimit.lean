import AdS4CFT3.ThermalHairHomogeneousStaticHorizonControlJacobian
import AdS4CFT3.ThermalHairHomogeneousStaticFamilyMixedDerivatives

/-!
# Genuine moving-horizon derivative identified by the exterior partial limits

When a physical gravity or scalar profile extends as
a joint C¹ function of parameter and areal radius
through the old horizon, the ordinary parameter and
radial derivatives there equal their actual finite
one-sided exterior limits. The derivative along the
moving horizon is consequently fixed+δR·radial.
This gives the analytic bridge between a computed
physical static cutoff/tip differential and the
ordinary derivative of the family observable, without
assuming that the old and moving horizons coincide.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem family_partial_limits_C1
    {Φ:ℝ×ℝ→E} {t R:ℝ} (H:ContDiffAt ℝ 1 Φ (t,R)):
    Tendsto (fun r=>deriv (fun x=>Φ (x,r)) t) (𝓝[>]R)
        (𝓝 (fderiv ℝ Φ (t,R) (1,0)))∧
      Tendsto (fun r=>deriv (fun x=>Φ (t,x)) r) (𝓝[>]R)
        (𝓝 (fderiv ℝ Φ (t,R) (0,1))):=by
  have C:ContDiffAt ℝ 0 (fderiv ℝ Φ) (t,R):=H.fderiv_right (by norm_num)
  have D:ContinuousAt (fderiv ℝ Φ) (t,R):=C.continuousAt
  have L:Tendsto (fun r:ℝ=>(t,r)) (𝓝[>]R) (𝓝 (t,R)):=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have P:∀ᶠ z in 𝓝 (t,R),DifferentiableAt ℝ Φ z:=
    (H.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt one_ne_zero)
  have P1:=L.eventually P
  have C1:ContinuousAt (fun z=>fderiv ℝ Φ z (1,0)) (t,R):=D.clm_apply continuousAt_const
  have C2:ContinuousAt (fun z=>fderiv ℝ Φ z (0,1)) (t,R):=D.clm_apply continuousAt_const
  constructor
  · apply (C1.tendsto.comp L).congr'
    filter_upwards [P1] with r hr
    exact (family_parameter_partial_fderiv hr).symm
  · apply (C2.tendsto.comp L).congr'
    filter_upwards [P1] with r hr
    exact (family_radial_partial_fderiv hr).symm

theorem moving_horizon_derivative_from_partial_limits
    {Φ:ℝ×ℝ→E} {rH:ℝ→ℝ} {t R δR:ℝ} {fixed radial:E}
    (r0:rH t=R) (r1:HasDerivAt rH δR t) (H:ContDiffAt ℝ 1 Φ (t,R))
    (F:Tendsto (fun r=>deriv (fun x=>Φ (x,r)) t) (𝓝[>]R) (𝓝 fixed))
    (D:Tendsto (fun r=>deriv (fun x=>Φ (t,x)) r) (𝓝[>]R) (𝓝 radial)):
    HasDerivAt (fun x=>Φ (x,rH x)) (fixed+δR • radial) t:=by
  obtain ⟨F0,D0⟩:=family_partial_limits_C1 H
  have f:=tendsto_nhds_unique F0 F
  have d:=tendsto_nhds_unique D0 D
  have curve:HasDerivAt (fun x:ℝ=>(x,rH x)) (1,δR) t:=(hasDerivAt_id' t).prodMk r1
  have P:HasFDerivAt Φ (fderiv ℝ Φ (t,R)) (t,rH t):=by
    rw [r0]
    exact H.differentiableAt_one.hasFDerivAt
  have E:=P.comp_hasDerivAt t curve
  have Z:fderiv ℝ Φ (t,R) (1,δR)=fixed+δR • radial:=by
    rw [show ((1,δR):ℝ×ℝ)=(1,0)+δR • ((0,1):ℝ×ℝ) by
      apply Prod.ext <;> simp, map_add,map_smul,f,d]
  simpa only [Function.comp_def,Z] using E

theorem moving_horizon_temperature_jet_from_partial_limits
    {K:ℝ×ℝ→ℝ} {rH:ℝ→ℝ} {t R δR fixed radial:ℝ}
    (r0:rH t=R) (r1:HasDerivAt rH δR t) (H:ContDiffAt ℝ 1 K (t,R))
    (F:Tendsto (fun r=>deriv (fun x=>K (x,r)) t) (𝓝[>]R) (𝓝 fixed))
    (D:Tendsto (fun r=>deriv (fun x=>K (t,x)) r) (𝓝[>]R) (𝓝 radial)):
    HasDerivAt (fun x=>K (x,rH x)/(4*Real.pi)) ((fixed+δR*radial)/(4*Real.pi)) t:=by
  simpa only [smul_eq_mul] using (moving_horizon_derivative_from_partial_limits r0 r1 H F D).div_const (4*Real.pi)

#print axioms moving_horizon_derivative_from_partial_limits
#print axioms moving_horizon_temperature_jet_from_partial_limits
end AdS4CFT3.Scalar.Thermal.Homogeneous
