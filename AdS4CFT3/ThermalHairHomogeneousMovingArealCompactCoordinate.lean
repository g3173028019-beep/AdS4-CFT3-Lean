import AdS4CFT3.ThermalHairHomogeneousMovingCompactProfileEvaluation

/-! # The original moving compact radial coordinate and its harmless UV evaluation term

For the genuine areal chart u(s,r)=(R(s)/r)²,
the fixed-physical-radius parameter derivative is
∂_s u=2 δR u/R. At the UV end u→0 from above.
A frozen compact profile whose u times radial derivative tends
to zero therefore has vanishing evaluation-motion contribution.
This is the exact analytic condition needed when the original
compact solution labels move with the horizon. It does not regard
fixed u as fixed physical r.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real Complex
open scoped Topology

abbrev PhysicalCompactInterval:=Set.Icc (0:ℝ) 1

def clampedPhysicalCompactCoordinate (u:ℝ):PhysicalCompactInterval:=
  ⟨max 0 (min u 1),le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clampedPhysicalCompactCoordinate_continuous:
    Continuous clampedPhysicalCompactCoordinate:=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

def physicalArealCompactCoordinate (R r:ℝ):ℝ:=(R/r)^2

def movingPhysicalCompactCoordinate (R:ℝ→ℝ) (s r:ℝ):PhysicalCompactInterval:=
  clampedPhysicalCompactCoordinate (physicalArealCompactCoordinate (R s) r)

def physicalCompactUV : PhysicalCompactInterval:=clampedPhysicalCompactCoordinate 0

theorem physicalArealCompact_parameter_jet
    {R:ℝ→ℝ} {t δR r:ℝ} (D:HasDerivAt R δR t)
    (Rp:0<R t) (rp:0<r):
    HasDerivAt (fun s=>physicalArealCompactCoordinate (R s) r)
      (2*δR/R t*physicalArealCompactCoordinate (R t) r) t:=by
  apply ((D.div_const r).fun_pow 2).congr_deriv
  change 2*(R t/r)^(2-1)*(δR/r)=2*δR/R t*(R t/r)^2
  norm_num
  field_simp [Rp.ne',rp.ne'] <;> ring

theorem physicalArealCompact_UV {R:ℝ} (Rp:0<R):
    Tendsto (physicalArealCompactCoordinate R) atTop (𝓝[>](0:ℝ)):=by
  have L:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul R).pow 2
  have C:Tendsto (physicalArealCompactCoordinate R) atTop (𝓝 0):=by
    change Tendsto (fun r:ℝ=>(R/r)^2) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,mul_zero,zero_pow (by norm_num:2≠0)] using L
  refine tendsto_nhdsWithin_iff.mpr ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  exact sq_pos_of_pos (div_pos Rp rp)

theorem movingPhysicalCompactCoordinate_UV {R:ℝ→ℝ} {t:ℝ} (Rp:0<R t):
    Tendsto (movingPhysicalCompactCoordinate R t) atTop (𝓝 physicalCompactUV):=
  clampedPhysicalCompactCoordinate_continuous.continuousAt.tendsto.comp
    ((physicalArealCompact_UV Rp).mono_right nhdsWithin_le_nhds)

theorem movingPhysicalCompactCoordinate_parameter_continuous
    {R:ℝ→ℝ} {t r:ℝ} (D:ContinuousAt R t):
    ContinuousAt (fun s=>movingPhysicalCompactCoordinate R s r) t:=
  clampedPhysicalCompactCoordinate_continuous.continuousAt.comp ((D.div_const r).pow 2)

theorem physical_frozen_profile_movement_jet
    {R:ℝ→ℝ} {t δR r:ℝ} (D:HasDerivAt R δR t)
    (Rp:0<R t) (rp:0<r)
    {F:ℝ→ℂ} (H:DifferentiableAt ℝ F (physicalArealCompactCoordinate (R t) r)):
    HasDerivAt (fun s=>F (physicalArealCompactCoordinate (R s) r))
      ((2*δR/R t:ℝ) • ((physicalArealCompactCoordinate (R t) r) •
        deriv F (physicalArealCompactCoordinate (R t) r))) t:=by
  apply (H.hasDerivAt.scomp t (physicalArealCompact_parameter_jet D Rp rp)).congr_deriv
  rw [smul_smul]

theorem physical_frozen_profile_movement_vanish
    {R:ℝ→ℝ} {t δR:ℝ} (Rp:0<R t) {F:ℝ→ℂ}
    (H:Tendsto (fun u:ℝ=>u • deriv F u) (𝓝[>](0:ℝ)) (𝓝 0)):
    Tendsto (fun r=>(2*δR/R t:ℝ) • ((physicalArealCompactCoordinate (R t) r) •
      deriv F (physicalArealCompactCoordinate (R t) r))) atTop (𝓝 0):=by
  have E:=(H.comp (physicalArealCompact_UV Rp)).const_smul (2*δR/R t)
  simpa only [Function.comp_def,smul_zero] using E

#print axioms physicalArealCompact_parameter_jet
#print axioms physical_frozen_profile_movement_vanish
end AdS4CFT3.Scalar.Thermal.Homogeneous
