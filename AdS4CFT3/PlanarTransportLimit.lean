import AdS4CFT3.PlanarVolterraFixed
/-! # Actual small-frequency response, including the finite dissipative piece
A dominated convergence theorem on the entire radial interval controls the
frequency-dependent nested integral. Its zero-frequency value is the difference
of squared horizon and boundary static amplitudes, not a formal power series. -/
noncomputable section
namespace AdS4CFT3.Planar.DC
open Real Complex Filter Set MeasureTheory
open scoped Topology
def source {a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):=lift (mode ha ht ω) 0
def absorb{a:ℝ}(ha:0≤a)(ht:a<3)(ω:ℝ):=1+2*tail a ω (mode ha ht ω) 0/source ha ht ω
lemma point_limit{a:ℝ}(ha:0≤a)(ht:a<3)(u:ℝ):Tendsto (fun ω:ℝ=>lift (mode ha ht ω) u) (𝓝 0) (𝓝 1):=by
  have e:Continuous (fun X:Space=>X (clip u)):=continuous_eval_const _
  exact e.continuousAt.tendsto.comp (uniform ha ht)
lemma source_limit{a:ℝ}(ha:0≤a)(ht:a<3):Tendsto (source ha ht) (𝓝 0) (𝓝 1):=point_limit ha ht 0
lemma eventually_bounded{a:ℝ}(ha:0≤a)(ht:a<3):∀ᶠ ω:ℝ in 𝓝 0,‖mode ha ht ω‖≤2:=by
  have h:=(uniform ha ht).norm;rw [norm_one] at h
  exact (h.eventually_const_lt (by norm_num:(0:ℝ)<1)).and (h.eventually_lt_const (by norm_num:(1:ℝ)<2)) |>.mono (fun _ w=>w.2.le)
lemma area {a:ℝ}(ha:0≤a): (∫t:ℝ in 0..1,(cropZ a t:ℂ)*(-(b a:ℂ)))=((h a:ℂ)^2-1)/2:=by
  have eq:(∫t:ℝ in 0..1,(cropZ a t:ℂ)*(-(b a:ℂ)))=∫t:ℝ in 0..1,(zeroMode a t:ℂ)*(-(b a:ℂ)):=by
    apply intervalIntegral.integral_congr;intro t ht;rw [uIcc_of_le zero_le_one] at ht;simp [cropZ,clip_val ht]
  rw [eq]
  have d(t:ℝ):HasDerivAt (fun x:ℝ=>(zeroMode a x:ℂ)^2/2) ((zeroMode a t:ℂ)*(-(b a:ℂ))) t:=by
    apply (((zD a t).ofReal_comp.fun_pow 2).div_const 2).congr_deriv;push_cast;ring
  have c:Continuous (fun t:ℝ=>(zeroMode a t:ℂ)*(-(b a:ℂ))):=by unfold zeroMode;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t) (c.intervalIntegrable ..),tip ha,mode0];push_cast;ring
theorem limit_tail {a:ℝ}(ha:0≤a)(ht:a<3):Tendsto (fun ω:ℝ=>tail a ω (mode ha ht ω) 0) (𝓝 0) (𝓝 (((h a:ℂ)^2-1)/2)):=by
  rw [←area ha]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>b a*2)
  · exact Eventually.of_forall (fun w=>(integrand_m ht w (mode ha ht w)).aestronglyMeasurable)
  · filter_upwards [eventually_bounded ha ht] with w hw;exact ae_of_all _ (fun t _=>(integrand_bound ha ht w _ t).trans (mul_le_mul_of_nonneg_left hw (bp ha)))
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun t _=>by
      have p: Tendsto (fun w:ℝ=>phase a w t) (𝓝 0) (𝓝 1):=by simpa using (phase_freq a t).continuousAt.tendsto (x:=(0:ℝ))
      simpa [integrand] using (((p.mul_const (cropZ a t:ℂ)).mul_const (-(b a:ℂ))).mul (point_limit ha ht t)))
theorem regular_limit {a:ℝ}(ha:0≤a)(ht:a<3):Tendsto (absorb ha ht) (𝓝 0) (𝓝 ((h a:ℂ)^2)):=by
  have s:=(((limit_tail ha ht).const_mul 2).div (source_limit ha ht) one_ne_zero).const_add 1
  rw [show (1:ℂ)+2*(((h a:ℂ)^2-1)/2)/1=(h a:ℂ)^2 by ring] at s;exact s
lemma boundary_nonzero {a:ℝ}(ha:0≤a)(ht:a<3){ω:ℝ}(p:abs ω<radius a):source ha ht ω≠0:=by
  have e:‖lift (mode ha ht ω) 0-1‖≤‖mode ha ht ω-1‖:=(mode ha ht ω-1).norm_coe_le_norm _
  have q:=e.trans (deviation ha ht ω);have g:=gain_nonnegative ha ht
  have pp:0<4*(1+gain a):=by positivity
  have t:abs ω*(4*(1+gain a))<1:=(lt_div_iff₀ pp).mp p
  unfold source;intro z;rw [z,zero_sub,norm_neg,norm_one] at q;nlinarith [abs_nonneg ω]
end AdS4CFT3.Planar.DC
