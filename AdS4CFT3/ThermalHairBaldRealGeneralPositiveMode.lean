import AdS4CFT3.ThermalHairBaldRealGeneralIncoming

/-!
# Positive actual real canonical branch at any pointwise-positive radius

The normalized nonextremal incoming scalar gives the exact two
canonical horizon readings. At positive growth the ordinary pair
tends to zero and is positive in a collar. At zero growth the field
has nonzero R^(3/2) limit, the normal tends to zero, and its exact
positive derivative makes the normal strictly positive outside.
The cooperative system then ensures global strict positivity without
assuming a positive branch in the boundary value problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z : ℝ}

def Incoming.Y (M : Incoming R lam z):ℝ→ℝ:=canonicalY M.phi
def Incoming.P (M : Incoming R lam z):ℝ→ℝ:=canonicalP R M.phi M.mom

theorem Incoming.mode (M : Incoming R lam z) (rp : 0<R) (hot : 1<3*R^2):
    RealWeyl.Mode R lam z M.Y M.P:=actual_master_transform rp hot M.equations

theorem Incoming.value_advanced (M : Incoming R lam z) {r : ℝ} (h : R<r):
    M.Y r=RealWeyl.advancedMaster (phase R z) M.advanced r:=by
  unfold Incoming.Y canonicalY RealWeyl.advancedMaster
  rw [M.advancedValue r h];ring

theorem Incoming.normal_advanced (M : Incoming R lam z) (rp : 0<R) {r : ℝ} (h : R<r):
    M.P r=RealWeyl.advancedMomentum R z (phase R z) M.advanced M.normal r:=by
  have p:=rp.trans h
  unfold Incoming.P canonicalP RealWeyl.advancedMomentum
  rw [M.advancedValue r h,M.advancedNormal r h]
  field_simp [p.ne',(sqrt_pos.mpr p).ne'];ring_nf;rw [sq_sqrt p.le];ring

theorem Incoming.growth_tip (M : Incoming R lam z) (rp : 0<R) (hot : 1<3*R^2) (zp : 0<z):
    Tendsto M.Y (𝓝[>]R) (𝓝 0) ∧ Tendsto M.P (𝓝[>]R) (𝓝 0):=by
  obtain ⟨A,B⟩:=RealWeyl.actual_growth_horizon_zero (R:=R) (z:=z) rp
    (phase_growth_tip rp hot zp) M.tip M.tipJet
  constructor
  · apply A.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    exact (M.value_advanced h).symm
  · apply B.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    exact (M.normal_advanced rp h).symm

theorem Incoming.growth_tip_positive (M : Incoming R lam z) (rp : 0<R) (zp : 0<z):
    ∀ᶠ r in 𝓝[>]R,0<M.Y r ∧ 0<M.P r:=by
  have E:=RealWeyl.actual_positive_horizon (R:=R) (z:=z) rp zp zero_lt_one
    (Eventually.of_forall (phase_positive R z)) M.tip M.tipJet
  filter_upwards [E,self_mem_nhdsWithin (s:=Ioi R)] with r h hr
  rw [M.value_advanced hr,M.normal_advanced rp hr];exact h

theorem Incoming.static_tip (M : Incoming R lam 0) (rp : 0<R):
    Tendsto M.Y (𝓝[>]R) (𝓝 (R*sqrt R)) ∧ Tendsto M.P (𝓝[>]R) (𝓝 0):=by
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have f:=RealWeyl.horizon_f_zero rp
  have v:Tendsto (fun r=>r*sqrt r*M.advanced r) (𝓝[>]R) (𝓝 (R*sqrt R)):=by
    simpa using (t.mul t.sqrt).mul M.tip
  have n:Tendsto (fun r=>sqrt r*(RealWeyl.f R r*M.normal r+(3/2)*RealWeyl.f R r/r*M.advanced r))
      (𝓝[>]R) (𝓝 0):=by
    simpa using t.sqrt.mul ((f.mul M.tipJet).add ((((f.const_mul (3/2:ℝ)).div t rp.ne').mul M.tip)))
  constructor
  · apply v.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    rw [M.value_advanced h,RealWeyl.advancedMaster,phase_static];ring
  · apply n.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with r h
    rw [M.normal_advanced rp h,RealWeyl.advancedMomentum,phase_static];ring

theorem Incoming.static_tip_positive (M : Incoming R lam 0) (rp : 0<R) (hot : 1<3*R^2)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2):
    ∀ᶠ r in 𝓝[>]R,0<M.Y r ∧ 0<M.P r:=by
  have H:=M.static_tip rp
  have pos:0<R*sqrt R:=mul_pos rp (sqrt_pos.mpr rp)
  have E:=H.1.eventually (Ioi_mem_nhds pos)
  obtain ⟨b,hb,B⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  have mode:=M.mode rp hot
  have mono:StrictMonoOn M.P (Ioo R b):=by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
      (fun r h=>(mode.p r h.1).continuousAt.continuousWithinAt)
    intro r h
    rw [interior_Ioo] at h
    rw [(mode.p r h.1).deriv]
    exact mul_pos (RealWeyl.both_coeff_positive (z:=0) rp hot lp h.1 warm).2 (B h)
  filter_upwards [Ioo_mem_nhdsGT hb] with r h
  have c:R<(R+r)/2:=by linarith [h.1]
  have d:(R+r)/2<r:=by linarith [h.1]
  have a:(R+r)/2∈Ioo R b:=⟨c,d.trans h.2⟩
  have P0:0≤M.P ((R+r)/2):=by
    apply le_of_tendsto H.2
    filter_upwards [Ioo_mem_nhdsGT c] with s hs
    exact (mono ⟨hs.1,hs.2.trans a.2⟩ a hs.2).le
  exact ⟨B h,P0.trans_lt (mono a h d)⟩

theorem Incoming.globally_positive (M : Incoming R lam z) (rp : 0<R) (hot : 1<3*R^2)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (zp : 0≤z):
    ∀r>R,0<M.Y r ∧ 0<M.P r:=by
  apply RealWeyl.positive_from_tip rp hot lp warm (M.mode rp hot)
  rcases eq_or_lt_of_le zp with e|e
  · subst z;exact M.static_tip_positive rp hot lp warm
  · exact M.growth_tip_positive rp e

#print axioms Incoming.growth_tip
#print axioms Incoming.static_tip_positive
#print axioms Incoming.globally_positive
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
