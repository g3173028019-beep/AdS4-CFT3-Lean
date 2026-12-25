import AdS4CFT3.ThermalHairBaldBFSeriesPhysicalMode
import AdS4CFT3.ThermalHairBaldBFRealMasterCompleteness

/-!
# Original scalar regular-mode completeness at the unit horizon

An arbitrary nonzero real scalar perturbation obeying the original
KG equations with the regular advanced scalar and derivative traces
has a proportional canonical pair to the explicit positive series.
This bridges physical regularity, strong physical BF traces and the
exact Robin threshold without presupposing an ingoing series.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

def canonicalY (φ : ℝ→ℝ) (r : ℝ):=r*sqrt r*φ r
def canonicalP (φ mom : ℝ→ℝ) (r : ℝ):=(mom r+(3/2)*(r*RealWeyl.f 1 r*φ r))/(r*sqrt r)
def originalN (φ mom : ℝ→ℝ) (r : ℝ):=r*sqrt r*((3/2)*φ r+mom r/(r*RealWeyl.f 1 r))

structure PhysicalScalar (lam z : ℝ) (φ mom : ℝ→ℝ) : Prop where
  value : ∀r>1,HasDerivAt φ (mom r/(r^2*RealWeyl.f 1 r)) r
  normal : ∀r>1,HasDerivAt mom ((z^2*r^2/RealWeyl.f 1 r+lam-9*r^2/4)*φ r) r

theorem unit_speed_jet {r : ℝ}:HasDerivAt (RealWeyl.f 1) (2*r) r:=by
  have e:RealWeyl.f 1=(fun x : ℝ=>x^2-1):=by funext x;simp [RealWeyl.f]
  rw [e];apply (((hasDerivAt_id' r).fun_pow 2).sub_const 1).congr_deriv;ring

theorem physical_to_canonical_rows {lam z : ℝ} {φ mom : ℝ→ℝ}
    (H : PhysicalScalar lam z φ mom):
    RealWeyl.Mode 1 lam z (canonicalY φ) (canonicalP φ mom):=by
  constructor
  · intro r h
    have p:0<r:=by linarith
    have t:=sqrt_pos.mpr p
    have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) h
    apply ((radius_weight_jet p).fun_mul (H.value r h)).congr_deriv
    dsimp [canonicalP,RealWeyl.kinetic];field_simp [p.ne',t.ne',f.ne']
    ring_nf;rw [sq_sqrt p.le];ring
  · intro r h
    have p:0<r:=by linarith
    have t:=sqrt_pos.mpr p
    have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) h
    have j:=((hasDerivAt_id' r).fun_mul (unit_speed_jet (r:=r))).fun_mul (H.value r h)
    apply (((H.normal r h).fun_add (j.const_mul (3/2:ℝ))).fun_div (radius_weight_jet p)
      (mul_ne_zero p.ne' t.ne')).congr_deriv
    dsimp [canonicalY,RealWeyl.potential,RealWeyl.angular,RealWeyl.f]
    have f0:r^2-1≠0:=by nlinarith
    simp only [one_pow,sub_self,mul_zero,zero_div,sub_zero]
    field_simp [p.ne',t.ne',f0]
    ring_nf;rw [sq_sqrt p.le];ring

theorem canonicalP_is_scaled_normal {φ mom : ℝ→ℝ} {r : ℝ} (h : 1<r):
    canonicalP φ mom r=RealWeyl.f 1 r/r^2*originalN φ mom r:=by
  have p:0<r:=by linarith
  have f:=RealWeyl.exterior_speed_pos (R:=1) (by norm_num) (by norm_num) h
  dsimp [canonicalP,originalN];field_simp [p.ne',(sqrt_pos.mpr p).ne',f.ne']
  ring_nf;rw [sq_sqrt p.le];ring

theorem original_trace_to_master {μ : ℝ} (mp : 0<μ) {φ mom : ℝ→ℝ} {a b : ℝ}
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (originalN φ mom) a b):
    RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (canonicalP φ mom) a b:=by
  have G:=RealWeyl.strong_momentum_trace (R:=1) mp B
  refine ⟨G.finite,G.normal.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
  rw [canonicalP_is_scaled_normal h]

theorem optical_clock_tip {z : ℝ} (zp : 0<z):Tendsto (clock z) (𝓝[>]1) (𝓝 0):=by
  have A: Tendsto (fun r=>amplitude z (coordinate r)) (𝓝[>]1) (𝓝 0):=
    (growing_phase_tip zp).comp coordinate_to_horizon
  have E:ContinuousAt (fun r : ℝ=>((r+1)/r)^z) 1:=by
    have f:ContinuousAt (fun r : ℝ=>(r+1)/r) 1:=by fun_prop (disch:=norm_num)
    exact (Real.continuousAt_rpow_const _ z (Or.inl (by norm_num))).comp f
  have b:Tendsto (fun r : ℝ=>((r+1)/r)^z) (𝓝[>]1) (𝓝 (2^z)):=by
    convert E.tendsto.mono_left nhdsWithin_le_nhds using 1;norm_num
  have C:=A.div b (Real.rpow_pos_of_pos (by norm_num) z).ne'
  change Tendsto (fun r=>amplitude z (coordinate r)/((r+1)/r)^z) (𝓝[>]1) (𝓝 (0/2^z)) at C
  rw [zero_div] at C
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r h
  change 1<r at h
  have p:0<r:=by linarith
  rw [exact_phase_factor h z,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos (by linarith) p) z).ne']

theorem physical_regular_master_tip {z : ℝ} (zp : 0<z) {φ mom A N : ℝ→ℝ} {a n : ℝ}
    (value:∀r>1,φ r=clock z r*A r)
    (normal:∀r>1,mom r=r^2*clock z r*(RealWeyl.f 1 r*N r+z*A r))
    (HA:Tendsto A (𝓝[>]1) (𝓝 a)) (HN:Tendsto N (𝓝[>]1) (𝓝 n)):
    Tendsto (canonicalY φ) (𝓝[>]1) (𝓝 0) ∧
    Tendsto (canonicalP φ mom) (𝓝[>]1) (𝓝 0):=by
  have G:=RealWeyl.actual_growth_horizon_zero (R:=1) (z:=z) (by norm_num) (optical_clock_tip zp) HA HN
  constructor
  · apply G.1.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r h
    rw [canonicalY,value r h];unfold RealWeyl.advancedMaster;ring
  · apply G.2.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r h
    change 1<r at h
    have p:0<r:=by linarith
    dsimp [RealWeyl.advancedMomentum,canonicalP];rw [normal r h,value r h]
    field_simp [p.ne',(sqrt_pos.mpr p).ne'];ring_nf;rw [sq_sqrt p.le];ring

theorem physical_real_robin_mode_classification {lam z μ κ : ℝ} (lp : 0<lam) (zp : 0<z) (mp : 0<μ)
    {φ mom A N : ℝ→ℝ} {a n α₀ β₀ : ℝ}
    (H : PhysicalScalar lam z φ mom)
    (value:∀r>1,φ r=clock z r*A r)
    (normal:∀r>1,mom r=r^2*clock z r*(RealWeyl.f 1 r*N r+z*A r))
    (HA:Tendsto A (𝓝[>]1) (𝓝 a)) (HN:Tendsto N (𝓝[>]1) (𝓝 n))
    (BF : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY φ) (originalN φ mom) α₀ β₀)
    (nonzero:∃r>1,φ r≠0 ∨ mom r≠0) (robin:κ*α₀=β₀):
    couplingRatio lam μ z=κ ∧ κ<couplingRatio lam μ 0:=by
  have tip:=physical_regular_master_tip zp value normal HA HN
  refine arbitrary_real_growth_requires_threshold lp zp mp (physical_to_canonical_rows H) tip.1 tip.2
    (original_trace_to_master mp BF) ?_ robin
  obtain ⟨r,h,nz⟩:=nonzero
  have p:0<r:=by linarith
  refine ⟨r,h,?_⟩
  by_contra! z
  have y:φ r=0:=by
    unfold canonicalY at z
    exact (mul_eq_zero.mp z.1).resolve_left (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')
  have q:mom r=0:=by
    have v:=z.2
    unfold canonicalP at v
    simp only [y,mul_zero,add_zero,div_eq_zero_iff] at v
    exact v.resolve_right (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')
  exact nz.elim (fun f=>f y) (fun f=>f q)

#print axioms physical_to_canonical_rows
#print axioms physical_regular_master_tip
#print axioms physical_real_robin_mode_classification
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
