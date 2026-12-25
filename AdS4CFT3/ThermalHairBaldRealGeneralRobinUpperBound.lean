import AdS4CFT3.ThermalHairBaldRealGeneralStrongBF

/-!
# An exact tail comparison for the real general-radius Robin ratio

Normalize the positive incoming master by its true BF source α>0.
Its momentum is increasing and bounded above by α. Since the
physical kinetic coefficient equals 1/r+O(r^-3), comparison with
log(r/μ)−1/r² gives a uniform upper bound on the finite response
β/α in terms of its value on any sufficiently large fixed cut.
The tail constant is independent of angular eigenvalue and frequency.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z α β μ : ℝ} {Y P : ℝ→ℝ}

theorem kinetic_fixed_tail {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):
    ∃b : ℝ,R<b ∧ 1≤b ∧ ∀r≥b,RealWeyl.kinetic R r≤1/r+2/r^3:=by
  have E:∀ᶠ r in atTop,r^3*(RealWeyl.kinetic R r-1/r)<2:=
    (kinetic_defect_scaled_limit rp hot).eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨d,D⟩:=eventually_atTop.mp E
  let b:=max (max d 1) (R+1)
  have hb:R<b:=(lt_add_one _).trans_le (le_max_right _ _)
  have bb:1≤b:=(le_max_right ..).trans (le_max_left ..)
  have db:d≤b:=(le_max_left ..).trans (le_max_left ..)
  refine ⟨b,hb,bb,?_⟩
  intro r h
  have rr:=rp.trans (hb.trans_le h)
  have p:=D r (db.trans h)
  have q:RealWeyl.kinetic R r-1/r≤2/r^3:=
    (le_div_iff₀ (pow_pos rr 3)).mpr (by simpa [mul_comm] using p.le)
  linarith

theorem source_bounds_momentum (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r)
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β):
    ∀r>R,P r≤α:=by
  have mono:=RealWeyl.momentum_monotone rp hot lp warm M (fun r h=>(positive r h).1)
  have t:=B.momentum_limit (RealWeyl.physical_log_limit mp)
  intro r h
  apply ge_of_tendsto t
  filter_upwards [eventually_gt_atTop r] with s hs
  exact (mono h (h.trans hs) hs).le

theorem finite_ratio_cut_upper_bound (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r) (ap : 0<α)
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β)
    {b : ℝ} (hb : R<b) (K : ∀r≥b,RealWeyl.kinetic R r≤1/r+2/r^3):
    β/α≤Y b/α-log (b/μ)+1/b^2:=by
  let F:=fun r=>Y r/α-log (r/μ)+1/r^2
  have bound:=source_bounds_momentum rp hot lp warm mp M positive B
  have D(r : ℝ)(h : b≤r):HasDerivAt F
      (RealWeyl.kinetic R r*P r/α-1/r-2/r^3) r:=by
    have er:=hb.trans_le h
    have rr:=rp.trans er
    have L:HasDerivAt (fun t=>log (t/μ)) (1/r) r:=by
      apply (((hasDerivAt_id' r).div_const μ).log (div_pos rr mp).ne').congr_deriv
      field_simp [rr.ne',mp.ne'] <;> ring
    have j:HasDerivAt (fun t : ℝ=>1/t^2) (-2/r^3) r:=by
      convert (hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 rr.ne') using 1
      field_simp [rr.ne'] <;> ring
    apply ((((M.y r er).div_const α).fun_sub L).fun_add j).congr_deriv
    ring
  have mono: AntitoneOn F (Ici b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici b)
      (fun r h=>(D r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ici] at h
      exact (D r h.le).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ici] at h
      rw [(D r h.le).deriv]
      have er:=hb.trans h
      have kk:0<RealWeyl.kinetic R r:=div_pos (rp.trans er) (RealWeyl.exterior_speed_pos rp hot er)
      have e:RealWeyl.kinetic R r*P r/α≤RealWeyl.kinetic R r:=
        (div_le_iff₀ ap).mpr (mul_le_mul_of_nonneg_left (bound r er) kk.le)
      linarith [K r h.le]
  have T:Tendsto F atTop (𝓝 (β/α)):=by
    have J:=B.finite.div_const α
    have I:Tendsto (fun r : ℝ=>1/r^2) atTop (𝓝 0):=by
      convert (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2 using 1
      · funext r;rw [one_div,←inv_pow]
      · norm_num
    have L:=J.add I
    change Tendsto (fun r=>(Y r-log (r/μ)*α)/α+1/r^2) atTop (𝓝 _) at L
    apply (show Tendsto (fun r=>(Y r-log (r/μ)*α)/α+1/r^2) atTop (𝓝 (β/α)) by simpa using L).congr'
    filter_upwards with r
    dsimp [F];field_simp [ap.ne'] <;> ring
  apply le_of_tendsto T
  filter_upwards [eventually_ge_atTop b] with r h
  exact mono (show b∈Ici b by simp) h h

#print axioms kinetic_fixed_tail
#print axioms finite_ratio_cut_upper_bound
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
