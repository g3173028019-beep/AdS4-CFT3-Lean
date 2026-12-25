import AdS4CFT3.ThermalHairBaldBFArbitraryFiniteTipAngularExclusion
import AdS4CFT3.ThermalHairPolarDynamicBaldCurrentGraviton
import AdS4CFT3.ThermalHairPolarDynamicActualBFWeight

/-! # Real physical BF readout for the current bald scalar perturbation

The physical scalar field v and original normal cell n
are the two decoupled KG rows at the massless hyperbolic
saddle. Their true BF master is Y=r√r v and
P=(n+3r f v/2)/(r√r). Even the static regularity condition
allows finite Y, not necessarily zero; P→0 is sufficient.
The strong physical logarithmic normal is related exactly
to P by f/r², whose O(r⁻²) difference preserves the full
logarithmic BF remainder.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open Polar.Flux Polar.Flux.DynamicChart
open scoped Topology

def realCurrentBFValue (v:ℝ→ℝ) (r:ℝ):ℝ:=r*sqrt r*v r
def realCurrentBFNormal (v n:ℝ→ℝ) (r:ℝ):ℝ:=(n r+(3/2)*(r*RealWeyl.f 1 r*v r))/(r*sqrt r)
def originalCurrentBFNormal (v n:ℝ→ℝ) (r:ℝ):ℝ:=r*sqrt r*((3/2)*v r+n r/(r*RealWeyl.f 1 r))

structure CurrentBaldScalarRealRows (lam z:ℝ) (v n:ℝ→ℝ):Prop where
  field : ∀r>1,HasDerivAt v (n r/(r^2*RealWeyl.f 1 r)) r
  normal : ∀r>1,HasDerivAt n ((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4)*v r) r

theorem current_BF_radius_weight_jet {r:ℝ} (rp:0<r):
    HasDerivAt (fun r:ℝ=>r*sqrt r) (3/2*sqrt r) r:=by
  have q:=sqrt_pos.mpr rp
  apply ((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_sqrt rp.ne')).congr_deriv
  field_simp [q.ne']
  nlinarith [sq_sqrt rp.le]

theorem current_BF_unit_speed_jet (r:ℝ):
    HasDerivAt (RealWeyl.f 1) (2*r) r:=by
  have E:RealWeyl.f 1=(fun r:ℝ=>r^2-1):=by funext x;simp [RealWeyl.f]
  rw [E]
  apply (((hasDerivAt_id' r).fun_pow 2).sub_const 1).congr_deriv
  ring

theorem current_BF_real_rows_to_master {lam z:ℝ} {v n:ℝ→ℝ}
    (A:CurrentBaldScalarRealRows lam z v n):
    RealWeyl.Mode 1 lam z (realCurrentBFValue v) (realCurrentBFNormal v n):=by
  constructor
  · intro r hr
    have rp:=zero_lt_one.trans hr
    have fp:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
    have q:=sqrt_pos.mpr rp
    apply ((current_BF_radius_weight_jet rp).fun_mul (A.field r hr)).congr_deriv
    dsimp [realCurrentBFNormal,RealWeyl.kinetic]
    field_simp [rp.ne',q.ne',fp.ne']
    ring_nf
    rw [sq_sqrt rp.le]
    ring
  · intro r hr
    have rp:=zero_lt_one.trans hr
    have fp:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
    have q:=sqrt_pos.mpr rp
    have J:=((hasDerivAt_id' r).fun_mul (current_BF_unit_speed_jet r)).fun_mul (A.field r hr)
    apply (((A.normal r hr).fun_add (J.const_mul (3/2:ℝ))).fun_div (current_BF_radius_weight_jet rp)
      (mul_ne_zero rp.ne' q.ne')).congr_deriv
    dsimp [realCurrentBFValue,RealWeyl.potential,RealWeyl.angular,RealWeyl.f]
    have f0:r^2-1≠0:=by nlinarith
    simp only [one_pow,sub_self,mul_zero,zero_div,sub_zero]
    field_simp [rp.ne',q.ne',f0]
    ring_nf
    rw [sq_sqrt rp.le]
    ring

theorem current_BF_normal_exact {v n:ℝ→ℝ} {r:ℝ} (hr:1<r):
    realCurrentBFNormal v n r=(1-r⁻¹^2)*originalCurrentBFNormal v n r:=by
  have rp:=zero_lt_one.trans hr
  have fp:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) hr
  have q:=sqrt_pos.mpr rp
  unfold realCurrentBFNormal originalCurrentBFNormal
  have F:RealWeyl.f 1 r=r^2-1:=by simp [RealWeyl.f]
  rw [F]
  have fn:r^2-1≠0:=by rw [←F];exact fp.ne'
  field_simp [rp.ne',q.ne',fn]
  ring_nf
  rw [sq_sqrt rp.le]
  ring

theorem current_BF_strong_trace_transport {v n:ℝ→ℝ} {μ a b:ℝ} (mp:0<μ)
    (B:RealWeyl.StrongBF (fun r=>log (r/μ)) (realCurrentBFValue v) (originalCurrentBFNormal v n) a b):
    RealWeyl.StrongBF (fun r=>log (r/μ)) (realCurrentBFValue v) (realCurrentBFNormal v n) a b:=by
  refine ⟨B.finite,?_⟩
  have i0:Tendsto (fun r:ℝ=>r⁻¹^2) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have f0:Tendsto (fun r:ℝ=>1-r⁻¹^2) atTop (𝓝 1):=by simpa using i0.const_sub 1
  have j:Tendsto (fun r=>log (r/μ)*(r⁻¹)^2) atTop (𝓝 0):=by
    apply (UVScale.shifted_log_small_power mp (by norm_num:0<(2:ℝ))).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [Real.rpow_two]
    ring
  apply (show Tendsto (fun r=>(1-r⁻¹^2)*(log (r/μ)*(originalCurrentBFNormal v n r-a))-
    (log (r/μ)*r⁻¹^2)*a) atTop (𝓝 0) by simpa using (f0.mul B.normal).sub (j.mul_const a)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  rw [current_BF_normal_exact hr]
  ring

theorem current_BF_finite_tip_master {v n:ℝ→ℝ} {v0:ℝ}
    (V:Tendsto v (𝓝[>](1:ℝ)) (𝓝 v0)) (N:Tendsto n (𝓝[>](1:ℝ)) (𝓝 0)):
    Tendsto (realCurrentBFValue v) (𝓝[>](1:ℝ)) (𝓝 v0)∧
      Tendsto (realCurrentBFNormal v n) (𝓝[>](1:ℝ)) (𝓝 0):=by
  have R:Tendsto (fun r:ℝ=>r) (𝓝[>](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have W:Tendsto (fun r:ℝ=>r*sqrt r) (𝓝[>](1:ℝ)) (𝓝 1):=by
    simpa using R.mul (Real.continuous_sqrt.continuousAt.tendsto.comp R)
  have S:Tendsto (RealWeyl.f 1) (𝓝[>](1:ℝ)) (𝓝 0):=by
    unfold RealWeyl.f
    simpa using (R.pow 2).sub_const 1
  refine ⟨?_,?_⟩
  · unfold realCurrentBFValue
    simpa using W.mul V
  · unfold realCurrentBFNormal
    simpa [Pi.div_def] using (N.add ((((R.mul S).mul V).const_mul (3/2:ℝ)))).div W one_ne_zero

theorem current_real_scalar_no_Robin {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam z μ κ a b v0:ℝ} {v n:ℝ→ℝ}
    (lp:0<lam) (zp:0≤z) (mp:0<μ)
    (κp:3*log 2+log μ≤κ)
    (A:CurrentBaldScalarRealRows lam z v n)
    (V:Tendsto v (𝓝[>](1:ℝ)) (𝓝 v0)) (N:Tendsto n (𝓝[>](1:ℝ)) (𝓝 0))
    (B:RealWeyl.StrongBF (fun r=>log (r/μ)) (realCurrentBFValue v) (originalCurrentBFNormal v n) a b)
    (Robin:κ*a=b):
    ∀r>1,v r=0∧n r=0:=by
  obtain ⟨HY,HP⟩:=current_BF_finite_tip_master V N
  have H:=arbitrary_finite_tip_bald_BF_no_Robin Ref lp zp mp κp (current_BF_real_rows_to_master A)
    HY HP (current_BF_strong_trace_transport mp B) Robin
  intro r hr
  have rp:=zero_lt_one.trans hr
  have q:=sqrt_pos.mpr rp
  obtain ⟨Y,P⟩:=H r hr
  have v0:v r=0:=(mul_eq_zero.mp Y).resolve_left (mul_ne_zero rp.ne' q.ne')
  have n0:n r=0:=by
    unfold realCurrentBFNormal at P
    simp only [v0,mul_zero,add_zero] at P
    exact (div_eq_zero_iff.mp P).resolve_right (mul_ne_zero rp.ne' q.ne')
  exact ⟨v0,n0⟩

#print axioms current_real_scalar_no_Robin
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

