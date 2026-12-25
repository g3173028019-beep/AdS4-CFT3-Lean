import AdS4CFT3.ThermalHairBaldRealGeneralResponseFamily
import AdS4CFT3.ThermalHairBaldRealGeneralSameFrequency

/-!
# Actual regular physical scalar modes at the arbitrary bald radius

The mode predicate contains the original KG equations, true
advanced field and normal, finite future tip, physical strong BF
traces and a nonzero mixed-source-free field. An arbitrary mode
need not be positive or normalized. Its canonical horizon
Wronskian with the explicitly selected positive real branch
vanishes, so the equal-frequency proportionality fixes its
physical Robin coupling to the genuine response ratio.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z μ κ : ℝ}

structure RegularMode (R lam z μ κ : ℝ) where
  phi : ℝ→ℝ
  mom : ℝ→ℝ
  advanced : ℝ→ℝ
  normal : ℝ→ℝ
  tipValue : ℝ
  tipNormal : ℝ
  α₀ : ℝ
  β₀ : ℝ
  equations : PhysicalScalar R lam z phi mom
  advancedValue : ∀r>R,phi r=phase R z r*advanced r
  advancedNormal : ∀r>R,mom r=r^2*phase R z r*(RealWeyl.f R r*normal r+z*advanced r)
  regularJet : ∀r>R,HasDerivAt advanced (normal r) r
  horizonField : Tendsto advanced (𝓝[>]R) (𝓝 tipValue)
  horizonNormal : Tendsto normal (𝓝[>]R) (𝓝 tipNormal)
  BF : RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY phi) (originalN R phi mom) α₀ β₀
  nontrivial : ∃r>R,phi r≠0 ∨ mom r≠0
  robin : κ*α₀=β₀

def RegularMode.Y (M : RegularMode R lam z μ κ):ℝ→ℝ:=canonicalY M.phi
def RegularMode.P (M : RegularMode R lam z μ κ):ℝ→ℝ:=canonicalP R M.phi M.mom

theorem RegularMode.master (M : RegularMode R lam z μ κ) (rp : 0<R) (hot : 1<3*R^2):
    RealWeyl.Mode R lam z M.Y M.P:=actual_master_transform rp hot M.equations

theorem RegularMode.value_reading (M : RegularMode R lam z μ κ) {r : ℝ} (h : R<r):
    M.Y r=RealWeyl.advancedMaster (phase R z) M.advanced r:=by
  unfold RegularMode.Y canonicalY RealWeyl.advancedMaster
  rw [M.advancedValue r h];ring

theorem RegularMode.normal_reading (M : RegularMode R lam z μ κ) (rp : 0<R) {r : ℝ} (h : R<r):
    M.P r=RealWeyl.advancedMomentum R z (phase R z) M.advanced M.normal r:=by
  have p:=rp.trans h
  unfold RegularMode.P canonicalP RealWeyl.advancedMomentum
  rw [M.advancedValue r h,M.advancedNormal r h]
  field_simp [p.ne',(sqrt_pos.mpr p).ne'];ring_nf;rw [sq_sqrt p.le];ring

theorem RegularMode.growth_tip (M : RegularMode R lam z μ κ) (rp : 0<R) (hot : 1<3*R^2) (zp : 0<z):
    Tendsto M.Y (𝓝[>]R) (𝓝 0) ∧ Tendsto M.P (𝓝[>]R) (𝓝 0):=by
  obtain ⟨A,B⟩:=RealWeyl.actual_growth_horizon_zero rp (phase_growth_tip rp hot zp) M.horizonField M.horizonNormal
  constructor
  · apply A.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    exact (M.value_reading h).symm
  · apply B.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    exact (M.normal_reading rp h).symm

theorem RegularMode.static_tip (M : RegularMode R lam 0 μ κ) (rp : 0<R):
    Tendsto M.Y (𝓝[>]R) (𝓝 (R*sqrt R*M.tipValue)) ∧ Tendsto M.P (𝓝[>]R) (𝓝 0):=by
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have f:=RealWeyl.horizon_f_zero rp
  have a:Tendsto (fun r=>r*sqrt r*M.advanced r) (𝓝[>]R) (𝓝 (R*sqrt R*M.tipValue)):=
    (t.mul t.sqrt).mul M.horizonField
  have b:Tendsto (fun r=>sqrt r*(RealWeyl.f R r*M.normal r+(3/2)*RealWeyl.f R r/r*M.advanced r))
      (𝓝[>]R) (𝓝 0):=by
    simpa using t.sqrt.mul ((f.mul M.horizonNormal).add
      ((((f.const_mul (3/2:ℝ)).div t rp.ne').mul M.horizonField)))
  constructor
  · apply a.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    rw [M.value_reading h,RealWeyl.advancedMaster,phase_static];ring
  · apply b.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    rw [M.normal_reading rp h,RealWeyl.advancedMomentum,phase_static];ring

theorem RegularMode.bracket_at_tip (M : RegularMode R lam z μ κ)
    (N : Incoming R lam z) (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z):
    Tendsto (RealWeyl.wronskian N.Y N.P M.Y M.P) (𝓝[>]R) (𝓝 0):=by
  unfold RealWeyl.wronskian
  rcases eq_or_lt_of_le zp with e|e
  · subst z
    have a:=N.static_tip rp
    have b:=M.static_tip rp
    simpa using (a.1.mul b.2).sub (a.2.mul b.1)
  · have a:=N.growth_tip rp hot e
    have b:=M.growth_tip rp hot e
    simpa using (a.1.mul b.2).sub (a.2.mul b.1)

theorem regular_mode_iff_ratio {rp : 0<R} {hot : 1<3*R^2}
    (F : ResponseFamily R lam rp hot) (lp : 0<lam) (warm : 6≤4*lam+9*R^2)
    (mp : 0<μ) (zp : 0≤z):
    Nonempty (RegularMode R lam z μ κ) ↔ F.ratio μ z=κ:=by
  let N:=selectedIncoming (lam:=lam) rp hot zp
  have P:=N.globally_positive rp hot lp warm zp
  have a:=F.real_source_positive lp warm zp
  constructor
  · rintro ⟨M⟩
    exact arbitrary_robin_root_of_zero_wronskian mp (N.mode rp hot) (M.master rp hot)
      (fun r h=>(P r h).1) a (F.real_master_trace mp zp)
      (physical_BF_to_canonical rp hot mp M.BF) (M.bracket_at_tip N rp hot zp)
      ((master_nontrivial_iff rp).mpr M.nontrivial) M.robin
  · intro e
    have robin:κ*F.α z=F.β μ z:=((div_eq_iff a.ne').mp e).symm
    have nonzero:∃r>R,N.phi r≠0 ∨ N.mom r≠0:=(master_nontrivial_iff rp).mp
      ⟨R+1,lt_add_one _,Or.inl (P (R+1) (lt_add_one _)).1.ne'⟩
    exact ⟨⟨N.phi,N.mom,N.advanced,N.normal,1,N.tipNormal,F.α z,F.β μ z,N.equations,
      N.advancedValue,N.advancedNormal,N.advancedJet,N.tip,N.tipJet,
      F.real_physical_trace mp zp,nonzero,robin⟩⟩

#print axioms regular_mode_iff_ratio
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
