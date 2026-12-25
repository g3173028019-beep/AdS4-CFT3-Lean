import AdS4CFT3.MixedLDPUpper
/-! # An exact observable: logarithmic probability of a one-sided rare charge
The event has a finite real logarithm at all sufficiently large ranks. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Real Set Filter
open scoped Topology
lemma inner_point (r x:ℝ) {ε:ℝ} (hε:0<ε):∃y:ℝ,x<y ∧ I r y<I r x+ε:=by
  have hc:Continuous (I r):=by unfold I rad;fun_prop
  have h0:∀ᶠ y:ℝ in 𝓝[>] x,x<y:=self_mem_nhdsWithin
  exact (h0.and (((hc.tendsto x).eventually (Iio_mem_nhds (show I r x<I r x+ε by linarith))).filter_mono nhdsWithin_le_nhds)).exists
lemma tail_bounds {k:ℕ} (hk:0<k) (m:ℝ) {x ε:ℝ} (hx:0≤x) (hε:0<ε):
    ∀ᶠ n:ℕ in atTop,
      exp ((-I (amp k m) x-ε)*Tilt.size n)≤P k n m 0 (Ici x) ∧
        P k n m 0 (Ici x)≤exp ((-I (amp k m) x+ε)*Tilt.size n):=by
  let r:=amp k m
  obtain ⟨y,hxy,hy⟩:=inner_point r x (show 0<ε/2 by positivity)
  have hL:=open_lower hk m (G:=Ioi x) isOpen_Ioi hxy (show 0<ε/2 by positivity)
  have hR:=Ici_upper hk m hx hε
  filter_upwards [hL,hR] with n hl hr
  refine ⟨(exp_le_exp.mpr (mul_le_mul_of_nonneg_right (show -I r x-ε≤ -(I r y+ε/2) by linarith)
    (show 0≤Tilt.size n by unfold Tilt.size;positivity))).trans (hl.trans (P_mono hk n m (by norm_num) Ioi_subset_Ici_self)),hr⟩
theorem tail_limit {k:ℕ} (hk:0<k) (m:ℝ) {x:ℝ} (hx:0≤x):
    Tendsto (fun n=>-log (P k n m 0 (Ici x))/Tilt.size n) atTop (𝓝 (I (amp k m) x)):=by
  let r:=amp k m
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tail_bounds hk m hx (show 0<ε/2 by positivity),eventually_gt_atTop (0:ℕ)] with n hN hn
  have hp:0<P k n m 0 (Ici x):=(exp_pos _).trans_le hN.1
  have hL:=log_le_log (exp_pos _) hN.1
  have hR:=log_le_log hp hN.2
  rw [log_exp] at hL hR
  have hs:=size_pos hn
  rw [Real.dist_eq,abs_lt];constructor
  · apply lt_sub_iff_add_lt.mpr
    rw [lt_div_iff₀ hs]
    nlinarith only [hR,mul_pos hε hs]
  · apply (sub_lt_iff_lt_add.mpr ?_)
    rw [div_lt_iff₀ hs];nlinarith only [hL,mul_pos hε hs]
end AdS4CFT3.MassGas.LDP
