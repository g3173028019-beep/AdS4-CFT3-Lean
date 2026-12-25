import AdS4CFT3.ThermalHairBaldBFPhysicalSeriesMaster

/-!
# Positive regular scalar master at the true unit-radius horizon

The power series has F(0)=1 and finite first two derivatives at the
future tip. Every positive real growth exponent has a positive master
and momentum throughout the physical exterior. The static endpoint
z=0 retains a nonzero master but zero momentum at the horizon, so
its Wronskian with a positive-growth master also vanishes there.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem wave_tip (c q : ℝ):wave c q 0=1:=by
  unfold wave
  simp [zero_pow]

theorem raw_positive {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (xp : 0≤x):
    0<raw lam z x:=by
  have p:=physical_params lp zp
  unfold raw wave
  have e:0≤∑'n : ℕ,coeff (cpar z) (productPar lam z) (n+1)*x^(n+1):=
    tsum_nonneg (fun n=>mul_nonneg (coeff_succ_bound p.1 p.2 n).1 (pow_nonneg xp _))
  linarith

theorem first_positive {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (xp : 0≤x) (x1 : x<1):
    0<first lam z x:=by
  have p:=physical_params lp zp
  have Q:=waveD_summable p.1 p.2 (x:=x) (by simpa [abs_of_nonneg xp] using x1)
  unfold first waveD
  rw [Q.tsum_eq_zero_add]
  have a:0<weighted (cpar z) (productPar lam z) 0:=weighted_positive (by linarith [p.1]) p.2 0
  have b:0≤∑'n : ℕ,weighted (cpar z) (productPar lam z) (n+1)*x^(n+1):=
    tsum_nonneg (fun n=>mul_nonneg (weighted_positive (by linarith [p.1]) p.2 (n+1)).le (pow_nonneg xp _))
  simp only [pow_zero,mul_one]
  linarith

theorem actual_branch_positive {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    ∀r>1,0<field lam z r ∧ 0<momentum lam z r:=by
  intro r hr
  have x:=coordinate_range hr
  have a:0<amplitude z (coordinate r):=Real.rpow_pos_of_pos x.1 _
  have f:=raw_positive lp zp x.1.le
  have g:=first_positive lp zp x.1.le x.2
  exact ⟨mul_pos a f,mul_pos (mul_pos (sub_pos.mpr x.2) a)
    (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) x.1) g) (mul_nonneg zp f.le))⟩

theorem coordinate_to_horizon:
    Tendsto coordinate (𝓝[>](1:ℝ)) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have j:coordinate 1=0:=by simp [coordinate]
    rw [←j];exact (coordinate_derivative zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have h:∀ᶠ r in 𝓝[>](1:ℝ),r∈Ioi (1:ℝ):=self_mem_nhdsWithin
    exact h.mono (fun r h=>(coordinate_range h).1)

theorem raw_tip_limit {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Tendsto (raw lam z) (𝓝[>]0) (𝓝 1):=by
  have p:=physical_params lp zp
  have J:=wave_first_jet p.1 p.2 (x:=0) (by norm_num)
  rw [←wave_tip (cpar z) (productPar lam z)]
  exact J.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem first_tip_limit {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Tendsto (first lam z) (𝓝[>]0) (𝓝 (first lam z 0)):=by
  have p:=physical_params lp zp
  exact (wave_second_jet p.1 p.2 (x:=0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem growing_phase_tip {z : ℝ} (zp : 0<z):Tendsto (amplitude z) (𝓝[>]0) (𝓝 0):=by
  have p:0<z/2:=by linarith
  have e:amplitude z 0=0:=Real.zero_rpow p.ne'
  have j:Tendsto (amplitude z) (𝓝[>](0:ℝ)) (𝓝 (amplitude z 0)):=(Real.continuousAt_rpow_const 0 (z/2) (Or.inr p.le)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [e] using j

theorem growth_master_tip {lam z : ℝ} (lp : 0<lam) (zp : 0<z):
    Tendsto (field lam z) (𝓝[>]1) (𝓝 0) ∧ Tendsto (momentum lam z) (𝓝[>]1) (𝓝 0):=by
  have X:Tendsto (fun x : ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F:=raw_tip_limit lp zp.le
  have D:=first_tip_limit lp zp.le
  have A:=growing_phase_tip zp
  constructor
  · unfold field fieldShape
    simpa [Function.comp_def] using (A.mul F).comp coordinate_to_horizon
  · unfold momentum momentumShape
    have j:=(((tendsto_const_nhds (x:=1)).sub X).mul A).mul (((X.mul D).const_mul 2).add (F.const_mul z))
    simpa [Function.comp_def,mul_assoc] using j.comp coordinate_to_horizon

theorem static_master_tip {lam : ℝ} (lp : 0<lam):
    Tendsto (field lam 0) (𝓝[>]1) (𝓝 1) ∧ Tendsto (momentum lam 0) (𝓝[>]1) (𝓝 0):=by
  have X:Tendsto (fun x : ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F:=raw_tip_limit lp (z:=0) le_rfl
  have D:=first_tip_limit lp (z:=0) le_rfl
  constructor
  · unfold field fieldShape amplitude
    simpa [Function.comp_def] using F.comp coordinate_to_horizon
  · unfold momentum momentumShape amplitude
    have j:=((tendsto_const_nhds (x:=1)).sub X).mul ((X.mul D).const_mul 2)
    simpa [Function.comp_def,mul_assoc] using j.comp coordinate_to_horizon

#print axioms actual_branch_positive
#print axioms growth_master_tip
#print axioms static_master_tip
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
