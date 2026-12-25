import AdS4CFT3.ThermalHairBaldRealGeneralRetardedSpectrum

/-!
# Uniform angular stability cutoff at every nonextremal bald radius

For λ large, the actual curvature-shifted scalar potential is
bounded below on any fixed radial interval by λ/(2(b+1)^3).
The positive normalized real master suppresses its cut value as
O(1/λ). The full mixed threshold tends to minus infinity uniformly
for all actual response families when λ→∞; for a fixed local Robin
coupling no sufficiently high compact harmonic has any
nonnegative real scalar mode or open-half-plane growing pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

def angularLargeBound (R : ℝ):ℝ:=max 2 (9*|mass R|/2)

theorem high_angular_warm {R lam : ℝ} (h : angularLargeBound R≤lam):
    0<lam ∧ 6≤4*lam+9*R^2:=by
  have p:(2:ℝ)≤lam:=(le_max_left ..).trans h
  exact ⟨by linarith,by nlinarith [sq_nonneg R]⟩

theorem angular_coefficient_lower {R lam r : ℝ}
    (large : angularLargeBound R≤lam) (h : 1≤r):
    lam/2≤RealWeyl.angular R lam r:=by
  have p:0<r:=zero_lt_one.trans_le h
  have m:9*|mass R|/2≤lam:=(le_max_right ..).trans large
  have e:-(9*|mass R|/4)≤9*mass R/(4*r):=by
    apply (le_div_iff₀ (mul_pos (by norm_num) p)).mpr
    have j:0≤|mass R| * (r-1):=mul_nonneg (abs_nonneg _) (sub_nonneg.mpr h)
    linarith [neg_abs_le (mass R)]
  have j:RealWeyl.angular R lam r=lam+3/4+9*mass R/(4*r):=by dsimp [RealWeyl.angular,mass];ring
  rw [j];linarith

theorem angular_potential_cut_lower {R lam z b : ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (hb : R<b) (b1 : 1≤b) (large : angularLargeBound R≤lam):
    ∀r∈Icc b (b+1),lam/(2*(b+1)^3)≤RealWeyl.potential R lam z r:=by
  intro r h
  have rr:=rp.trans (hb.trans_le h.1)
  have f:=RealWeyl.exterior_speed_pos rp hot (hb.trans_le h.1)
  have P:=high_angular_warm large
  have e:=angular_coefficient_lower large (b1.trans h.1)
  have d:r^3≤(b+1)^3:=pow_le_pow_left₀ rr.le h.2 3
  calc lam/(2*(b+1)^3)=(lam/2)/(b+1)^3:=by
         have f:b+1≠0:=by linarith
         field_simp [f]
       _≤(lam/2)/r^3:=div_le_div_of_nonneg_left (by linarith [P.1]) (pow_pos rr 3) d
       _≤RealWeyl.angular R lam r/r^3:=div_le_div_of_nonneg_right e (pow_nonneg rr.le 3)
       _≤RealWeyl.potential R lam z r:=by
         unfold RealWeyl.potential
         exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (mul_nonneg rr.le f.le))

theorem ResponseFamily.angular_cut_ratio_bound (F : ResponseFamily R lam rp hot)
    (large : angularLargeBound R≤lam) {μ z b : ℝ} (mp : 0<μ) (zp : 0≤z)
    (hb : R<b) (b1 : 1≤b) (K : ∀r≥b,RealWeyl.kinetic R r≤1/r+2/r^3):
    F.ratio μ z≤2*(b+1)^3/lam-log (b/μ)+1/b^2:=by
  obtain ⟨lp,warm⟩:=high_angular_warm large
  let M:=selectedIncoming (lam:=lam) rp hot zp
  have P:=M.globally_positive rp hot lp warm zp
  have A:=F.real_source_positive lp warm zp
  have B:=F.real_master_trace mp zp
  have q:0<lam/(2*(b+1)^3):=div_pos lp (mul_pos (by norm_num) (pow_pos (by linarith) 3))
  have J:=unit_cut_suppression rp hot lp warm mp (M.mode rp hot) P A B hb q
    (angular_potential_cut_lower rp hot hb b1 large)
  have e:1/(lam/(2*(b+1)^3))=2*(b+1)^3/lam:=by rw [one_div,inv_div]
  rw [e] at J
  have T:=finite_ratio_cut_upper_bound rp hot lp warm mp (M.mode rp hot) P A B hb K
  unfold ResponseFamily.ratio
  linarith

theorem uniformly_high_angular_threshold (rp : 0<R) (hot : 1<3*R^2) {μ κ : ℝ} (mp : 0<μ):
    ∃ L>0,∀lam≥L,0<lam ∧ 6≤4*lam+9*R^2 ∧
      ∀F : ResponseFamily R lam rp hot,F.ratio μ 0<κ:=by
  obtain ⟨b₀,h₀,b₁,K⟩:=kinetic_fixed_tail rp hot
  have T:Tendsto (fun b=>log (b/μ)) atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  obtain ⟨b,hb,lb⟩:=((eventually_ge_atTop b₀).and (T.eventually (eventually_gt_atTop (2-κ)))).exists
  have er:=h₀.trans_le hb
  have one:=b₁.trans hb
  have bp:=rp.trans er
  let L:=max (angularLargeBound R) (2*(b+1)^3)
  have q:0<L:=lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
    ((le_max_left ..).trans (le_max_left ..))
  refine ⟨L,q,fun lam h=>?_⟩
  have large:angularLargeBound R≤lam:=(le_max_left ..).trans h
  obtain ⟨lp,warm⟩:=high_angular_warm large
  refine ⟨lp,warm,fun F=>?_⟩
  have B:=F.angular_cut_ratio_bound large mp le_rfl er one (fun r hr=>K r (hb.trans hr))
  have x:2*(b+1)^3/lam≤1:=(div_le_iff₀ lp).mpr (by simpa using (le_max_right (angularLargeBound R) (2*(b+1)^3)).trans h)
  have y:1/b^2≤1:=(div_le_iff₀ (pow_pos bp 2)).mpr (by nlinarith)
  linarith

theorem high_angular_no_growing_poles (rp : 0<R) (hot : 1<3*R^2) {μ κ : ℝ} (mp : 0<μ):
    ∃ L>0,∀lam≥L,Nonempty (ResponseFamily R lam rp hot) ∧
      ∀F : ResponseFamily R lam rp hot,
        (∀z≥0,IsEmpty (RegularMode R lam z μ κ)) ∧
        ∀v : ℂ,0<v.re → AnalyticAt ℂ (F.susceptibility μ κ) v:=by
  obtain ⟨L,Lp,H⟩:=uniformly_high_angular_threshold rp hot (κ:=κ) mp
  refine ⟨L,Lp,fun lam h=>?_⟩
  obtain ⟨lp,warm,K⟩:=H lam h
  exact ⟨exists_response_family rp hot lp warm,fun F=>
    ⟨above_static_threshold_no_real_modes F lp warm mp (K F),
      fun v p=>F.holomorphic_stable_mixed lp warm mp (K F).le p⟩⟩

#print axioms uniformly_high_angular_threshold
#print axioms high_angular_no_growing_poles
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
