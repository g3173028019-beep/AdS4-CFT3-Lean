import AdS4CFT3.ThermalHairBaldBFFullStaticCompleteness

/-!
# Exact physical scalar spectrum on the nonnegative real growth axis

The unique static critical coupling is necessary for every physical
regular scalar at z=0, and is realized by the explicit regular mode.
Combining with the positive-real theorem separates the stable real
axis, the static critical point, and the single positive root.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem physical_static_master_tip {lam μ κ : ℝ} (M : RegularPhysicalMode lam 0 μ κ):
    Tendsto (canonicalY M.phi) (𝓝[>]1) (𝓝 M.tipValue) ∧
      Tendsto (canonicalP M.phi M.pi) (𝓝[>]1) (𝓝 0):=by
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]1) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have f:=RealWeyl.horizon_f_zero (R:=1) zero_lt_one
  have val:∀r>1,M.phi r=M.advanced r:=by
    intro r h;simpa [clock] using M.regularField r h
  have norm:∀r>1,M.pi r=r^2*RealWeyl.f 1 r*M.normal r:=by
    intro r h;rw [M.regularNormal r h];simp [clock];ring
  constructor
  · have j: Tendsto (fun r=>r*sqrt r*M.advanced r) (𝓝[>]1) (𝓝 M.tipValue):=by
      simpa using (t.mul t.sqrt).mul M.horizonField
    apply j.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r h
    rw [canonicalY,val r h]
  · have j: Tendsto (fun r=>sqrt r*RealWeyl.f 1 r*(M.normal r+(3/2)/r*M.advanced r)) (𝓝[>]1) (𝓝 0):=by
      simpa using (t.sqrt.mul f).mul (M.horizonNormal.add
        (((tendsto_const_nhds (x:=(3/2:ℝ))).div t one_ne_zero).mul M.horizonField))
    apply j.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with r h
    change 1<r at h
    have rp:0<r:=by linarith
    rw [canonicalP,val r h,norm r h]
    field_simp [rp.ne',(sqrt_pos.mpr rp).ne'];ring_nf;rw [sq_sqrt rp.le];ring

theorem exact_static_physical_spectrum {lam μ κ : ℝ} (lp : 0<lam) (mp : 0<μ):
    Nonempty (RegularPhysicalMode lam 0 μ κ) ↔ κ=couplingRatio lam μ 0:=by
  constructor
  · rintro ⟨M⟩
    have T:=physical_static_master_tip M
    refine static_master_robin_critical lp mp (physical_to_canonical_rows M.KG) T.1 T.2
      (original_trace_to_master mp M.BF) ?_ M.robin
    obtain ⟨r,h,nz⟩:=M.nontrivial
    have p:0<r:=by linarith
    refine ⟨r,h,?_⟩
    by_contra! e
    have y:M.phi r=0:=(mul_eq_zero.mp e.1).resolve_left (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')
    have q:=e.2
    simp only [canonicalP,y,mul_zero,add_zero,div_eq_zero_iff] at q
    exact nz.elim (fun k=>k y) (fun k=>k (q.resolve_right (mul_ne_zero p.ne' (sqrt_pos.mpr p).ne')))
  · intro e;subst κ;exact static_mode_at_actual_threshold lp mp

theorem real_axis_above_threshold_empty {lam μ κ : ℝ} (lp : 0<lam) (mp : 0<μ)
    (h : couplingRatio lam μ 0<κ):
    ∀z≥0,IsEmpty (RegularPhysicalMode lam z μ κ):=by
  intro z zp
  rcases eq_or_lt_of_le zp with e|e
  · subst z
    constructor
    intro M
    exact h.ne (((exact_static_physical_spectrum lp mp).mp ⟨M⟩).symm)
  · exact no_positive_physical_mode lp mp h.le z e

#print axioms exact_static_physical_spectrum
#print axioms real_axis_above_threshold_empty
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
