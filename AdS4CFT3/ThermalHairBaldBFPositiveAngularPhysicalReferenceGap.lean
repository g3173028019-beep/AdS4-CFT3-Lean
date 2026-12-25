import AdS4CFT3.ThermalHairBaldBFConstantReferencePhysicalMode
import AdS4CFT3.ThermalHairBaldBFSeriesBoundaryMaster
import AdS4CFT3.ThermalHairBaldBFSeriesHorizonMaster

/-! # Physical λ>0 scalar threshold strictly below the homogeneous reference

The physical normalization of the actual homogeneous unit-radius
marginal solution is α=1, β=3log2+log μ, verified from its
actual reduced reference profile and refined logarithmic flux.
For every positive compact harmonic λ and real z≥0, compare
its original exact incoming hypergeometric master with that
true reference. The cross-Wronskian derivative is strictly
positive because the positive angular load λ/r³ remains
even at z=0. Horizon Wronskian zero and genuine strong BF
boundary traces yield the strict physical Robin gap, hence
a scalar mode with κ≥χcrit cannot be source free. This
does not yet assert the coupled finite-hair statement.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

theorem constant_reference_log_limit {μ:ℝ} (mp:0<μ):
    RealWeyl.LogLimit (fun r=>Real.log (r/μ)):=by
  have l:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  exact ⟨l.eventually (eventually_ne_atTop 0),tendsto_inv_atTop_zero.comp l⟩

theorem constant_reference_positive_angular_wronskian_jet
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux)
    {lam z r:ℝ} (lp:0<lam) (zp:0≤z) (hr:1<r):
    HasDerivAt (RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field lam z) (momentum lam z))
      ((z^2/(r*RealWeyl.f 1 r)+lam/r^3)*constantReferenceField red r*field lam z r) r:=by
  have W:=actual_constant_reference_weyl_mode A
  have B:=actual_scalar_mode lp zp
  convert ((W.y r hr).fun_mul (B.p r hr)).fun_sub ((W.p r hr).fun_mul (B.y r hr)) using 1
  · rfl
  · unfold RealWeyl.potential RealWeyl.angular RealWeyl.kinetic
    ring

theorem constant_reference_positive_angular_wronskian_strict
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux)
    {lam z:ℝ} (lp:0<lam) (zp:0≤z):
    StrictMonoOn (RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field lam z) (momentum lam z)) (Ioi 1):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1)
    (fun r h=>(constant_reference_positive_angular_wronskian_jet A lp zp h).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioi] at hr
  rw [(constant_reference_positive_angular_wronskian_jet A lp zp hr).deriv]
  have rp:0<r:=zero_lt_one.trans hr
  have F:=RealWeyl.exterior_speed_pos (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<3*1^2) hr
  have P:0<constantReferenceField red r:=A.positive _ (constant_reference_coordinate_positive rp)
  exact mul_pos (mul_pos (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (mul_nonneg rp.le F.le))
    (div_pos lp (pow_pos rp _))) P) (actual_branch_positive lp zp r hr).1

theorem constant_reference_positive_angular_horizon_wronskian
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux)
    {lam z:ℝ} (lp:0<lam) (zp:0≤z):
    Tendsto (RealWeyl.wronskian (constantReferenceField red) (constantReferenceMomentum flux)
      (field lam z) (momentum lam z)) (𝓝[>](1:ℝ)) (𝓝 0):=by
  obtain ⟨R,S⟩:=actual_constant_reference_horizon_readouts A
  unfold RealWeyl.wronskian
  rcases eq_or_lt_of_le zp with h|h
  · subst z
    have K:=static_master_tip lp
    simpa using (R.mul K.2).sub (S.mul K.1)
  · have K:=growth_master_tip lp h
    simpa using (R.mul K.2).sub (S.mul K.1)

theorem actual_positive_harmonic_physical_BF_below_constant_threshold
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux)
    {lam z μ:ℝ} (lp:0<lam) (zp:0≤z) (mp:0<μ):
    β lam z μ/α lam z<3*Real.log 2+Real.log μ:=by
  have p:=physical_params lp zp
  have ap:0<α lam z:=mul_pos (by norm_num) (logCoefficient_positive p.1 p.2)
  have E:=actual_constant_reference_physical_BF A mp
  have F:=physical_BF_trace lp zp mp
  have W:=RealWeyl.strict_endpoint_gap (constant_reference_positive_angular_wronskian_strict A lp zp)
    (constant_reference_positive_angular_horizon_wronskian A lp zp)
    (E.weyl_limit (constant_reference_log_limit mp) F)
  apply (div_lt_iff₀ ap).mpr
  linarith

theorem actual_positive_harmonic_no_regular_scalar_robin_root
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux)
    {lam z μ κ:ℝ} (lp:0<lam) (zp:0≤z) (mp:0<μ)
    (κp:3*Real.log 2+Real.log μ≤κ):
    κ*α lam z≠β lam z μ:=by
  have p:=physical_params lp zp
  have ap:0<α lam z:=mul_pos (by norm_num) (logCoefficient_positive p.1 p.2)
  have H:=actual_positive_harmonic_physical_BF_below_constant_threshold A lp zp mp
  have e:=((div_lt_iff₀ ap).mp (H.trans_le κp))
  exact e.ne.symm

#print axioms actual_positive_harmonic_physical_BF_below_constant_threshold
#print axioms actual_positive_harmonic_no_regular_scalar_robin_root
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
