import AdS4CFT3.ThermalHairHomogeneousPhysicalCompactHorizonMotion

/-! # Genuine compact-profile variation at a moving horizon, without joint C¹ extension

An original field near the horizon is represented by a
Banach-differentiable continuous compact profile Q(s)
in u=(R(s)/r)². Its frozen radial gradient is known
through the actual physical radial derivative of the base
field. The coordinate motion contribution to the ordinary
fixed-r parameter derivative is exactly
     −δR/R * r * F_r(t,r).
Thus at the horizon its limit is −δR times the actual
horizon slope. No joint chart extension at the old
moving horizon, and no separate compact normal rate,
is assumed. The profile representation is local near
the horizon, so it accommodates divergent UV fields.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem moving_compact_horizon_fixed_radius_jet
    {R:ℝ→ℝ} {t δR b r:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    (hr:r∈Ioo (R t) b)
    {F:ℝ→ℝ→ℂ} {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)}
    (QD:HasDerivAt Q Q1 t)
    (H:∀x∈Ioo (R t) b,∀ᶠ s in 𝓝 t,F s x=Q s (movingPhysicalCompactCoordinate R s x))
    (smooth:DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t)) (physicalArealCompactCoordinate (R t) r)):
    HasDerivAt (fun s=>F s r)
      (Q1 (movingPhysicalCompactCoordinate R t r)+(-δR/R t*r) • deriv (F t) r) t:=by
  let f:=frozenPhysicalCompactProfile (Q t)
  have rr:=Rp.trans hr.1
  have ur:=legacyCompactArealRadial_jet (R:=R t) rr.ne'
  have J:HasDerivAt (F t) (legacyCompactArealRadial (R t) r • deriv f (physicalArealCompactCoordinate (R t) r)) r:=by
    apply (smooth.hasDerivAt.scomp r ur).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x X
    exact (H x X).self_of_nhds
  have us:=physicalArealCompact_parameter_jet D Rp rr
  have K:HasDerivAt (fun s=>Q t (movingPhysicalCompactCoordinate R s r))
      ((-δR/R t*r) • deriv (F t) r) t:=by
    apply (smooth.hasDerivAt.scomp t us).congr_deriv
    rw [J.deriv,smul_smul,←physicalArealCompact_motion_over_radial Rp rr]
  have V:=moving_compact_profile_evaluation_jet QD
    (movingPhysicalCompactCoordinate_parameter_continuous D.continuousAt) K
  exact V.congr_of_eventuallyEq (H r hr)

theorem moving_compact_horizon_parameter_limit
    {R:ℝ→ℝ} {t δR b:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (B:R t<b)
    {F:ℝ→ℝ→ℂ} {Q:ℝ→C(PhysicalCompactInterval,ℂ)} {Q1:C(PhysicalCompactInterval,ℂ)} {pH:ℂ}
    (QD:HasDerivAt Q Q1 t)
    (H:∀x∈Ioo (R t) b,∀ᶠ s in 𝓝 t,F s x=Q s (movingPhysicalCompactCoordinate R s x))
    (smooth:∀r∈Ioo (R t) b,DifferentiableAt ℝ (frozenPhysicalCompactProfile (Q t))
      (physicalArealCompactCoordinate (R t) r))
    (N:Tendsto (deriv (F t)) (𝓝[>]R t) (𝓝 pH)):
    Tendsto (fun r=>deriv (fun s=>F s r) t) (𝓝[>]R t)
      (𝓝 (Q1 physicalCompactHorizon-δR • pH)):=by
  have U:=movingPhysicalCompactCoordinate_horizon (R:=R) Rp
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]R t) (𝓝 (R t)):=nhdsWithin_le_nhds
  have M:=((I.const_mul (-δR/R t)).smul N)
  have L:=((Q1.continuous.continuousAt.tendsto.comp U).add M)
  have e:(-δR/R t)*(R t)= -δR:=by field_simp [Rp.ne']
  rw [e,neg_smul,←sub_eq_add_neg] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin,Iio_mem_nhds B |> mem_nhdsWithin_of_mem_nhds] with r hr hB
  exact (moving_compact_horizon_fixed_radius_jet D Rp ⟨hr,hB⟩ QD H (smooth r ⟨hr,hB⟩)).deriv.symm

#print axioms moving_compact_horizon_fixed_radius_jet
#print axioms moving_compact_horizon_parameter_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
