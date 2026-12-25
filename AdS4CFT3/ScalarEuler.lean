import AdS4CFT3.ScalarInteger
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! The actual finite part of the resonant radial integral. A Schwinger
involution and integration by parts give the Euler constant, without any
Bessel series or finite-part axiom. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section

private def eweight (b t : ℝ) := exp (-t-b/t)
private def elogr (b t : ℝ) := eweight b t*log t
private theorem wt_upper {b t : ℝ} (hb : 0≤b) (ht : 0<t) : eweight b t≤exp (-t) :=
  exp_le_exp.mpr (sub_le_self _ (div_nonneg hb ht.le))
private theorem wt_integrable {b : ℝ} (hb : 0≤b) : IntegrableOn (eweight b) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono' (show Measurable (eweight b) by unfold eweight;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (Real.norm_of_nonneg (exp_pos _).le).trans_le (wt_upper hb ht)

private theorem elog_base_integrable : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  have h := eulerMascheroniConstant_eq_neg_integral_log
  linarith [one_half_lt_eulerMascheroniConstant]

private theorem elog_norm {b t : ℝ} (hb : 0≤b) (ht : 0<t) : ‖elogr b t‖≤‖log t*exp (-t)‖ := by
  simp only [elogr,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  rw [abs_of_pos (show 0<eweight b t from exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left (wt_upper hb ht) (abs_nonneg _)

private theorem elog_integrable {b : ℝ} (hb : 0≤b) : IntegrableOn (elogr b) (Ioi 0) := by
  apply elog_base_integrable.norm.mono' (show Measurable (elogr b) by unfold elogr eweight;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using elog_norm hb ht

/-- Inversion t ↦ b/t of positive-axis Bochner integrals, with its Jacobian. -/
theorem schwinger_inversion {b : ℝ} (hb : 0<b) (g : ℝ→ℝ) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t : ℝ => b/t^2*g (b/t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, b/t^2*g (b/t))=∫t in Ioi 0,g t := by
  let h := fun y : ℝ => b*g (b*y)
  have hhi : IntegrableOn h (Ioi 0) := by
    apply Integrable.const_mul _ b
    apply (integrableOn_Ioi_comp_mul_left_iff g 0 hb).2;simpa using hg
  have hhe : (∫y in Ioi 0,h y)=∫t in Ioi 0,g t := by
    unfold h;rw [integral_const_mul,integral_comp_mul_left_Ioi g 0 hb,mul_zero,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
  have hrewrite (t : ℝ) (ht : 0<t) : ((abs (-1:ℝ) *t^((-1:ℝ)-1)) • h (t^(-1:ℝ))) = b/t^2*g (b/t) := by
    rw [show (-1:ℝ)-1= -(2:ℝ) by norm_num,Real.rpow_neg ht.le, Real.rpow_two, Real.rpow_neg_one,smul_eq_mul]
    simp only [abs_neg,abs_one,one_mul,h];rw [←div_eq_mul_inv];ring
  constructor
  · apply ((integrableOn_Ioi_comp_rpow_iff h (by norm_num : (-1:ℝ)≠0)).2 hhi).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using hrewrite t ht
  · calc
      _ = ∫t:ℝ in Ioi 0, ((abs (-1:ℝ) *t^((-1:ℝ)-1)) • h (t^(-1:ℝ))) := setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hrewrite t ht).symm)
      _ = _ := (integral_comp_rpow_Ioi h (by norm_num : (-1:ℝ)≠0)).trans hhe

private theorem wt_bound_t {b t : ℝ} (hb : 0<b) (ht : 0<t) : eweight b t≤t/b := by
  apply (exp_le_exp.mpr (show -t-b/t≤ -(b/t) by linarith)).trans
  have h := (mul_exp_neg_le_exp_neg_one (b/t)).trans (by norm_num : exp (-1:ℝ)≤1)
  apply (le_div_iff₀ hb).2
  have hr : exp (-(b/t))*b/t≤1 := by convert h using 1;ring
  simpa using (div_le_iff₀ ht).mp hr

/-- Exact symmetric integration-by-parts identity before regulator removal. -/
private theorem schwinger_log_identity {b : ℝ} (hb : 0<b) :
    deriv (modeProfile 1) b=log b*modeProfile 1 b-2*(∫t in Ioi 0, elogr b t) := by
  let E := eweight b
  let J := elogr b
  let g := fun t : ℝ => log b*E t-J t
  let U := fun t : ℝ => (-1+b/t^2)*E t
  have hE := wt_integrable hb.le
  have hJ := elog_integrable hb.le
  have hg : IntegrableOn g (Ioi 0) := (hE.const_mul _).sub hJ
  have hinv (t : ℝ) (ht : 0<t) : g (b/t)=J t := by
    have he : E (b/t)=E t := by unfold E eweight;congr 1;field_simp[hb.ne',ht.ne'];ring
    change log b*E (b/t)-E (b/t)*log (b/t)=E t*log t
    rw [he,log_div hb.ne' ht.ne'];ring
  obtain ⟨hii,hie⟩ := schwinger_inversion hb g hg
  have hfun : (fun t:ℝ => b/t^2*g (b/t))=ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t=>b/t^2*J t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using congrArg _ (hinv t ht)
  have hI := hii.congr hfun
  rw [integral_congr_ae hfun] at hie
  have hU : IntegrableOn (U*(fun t=>log t)) (Ioi 0) := by
    apply (hI.sub hJ).congr
    exact Eventually.of_forall (fun t => by change b/t^2*(E t*log t)-E t*log t=(-1+b/t^2)*E t*log t;ring)
  have hEder (t : ℝ) (ht : t∈Ioi 0) : HasDerivAt E (U t) t := by
    apply (((hasDerivAt_id t).neg.sub ((hasDerivAt_const t b).div (hasDerivAt_id t) (show 0<t from ht).ne')).exp).congr_deriv
    dsimp[U,E,eweight];ring
  have hLE : IntegrableOn (E*(fun t:ℝ=>t⁻¹)) (Ioi 0) := by
    simpa only [Pi.mul_def,←div_eq_mul_inv,E,eweight] using (resonant_slope_integral hb).1
  have hnear : Tendsto (E*log) (𝓝[>](0:ℝ)) (𝓝 0) := by
    have H := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).norm).div_const b
    simp only [rpow_one,norm_zero,zero_div] at H
    apply squeeze_zero_norm' _ H
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0<t := ht
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos hp,abs_of_pos (show 0<E t from exp_pos _)]
    calc E t*|log t| ≤ (t/b)*|log t| := mul_le_mul_of_nonneg_right (wt_bound_t hb hp) (abs_nonneg _)
      _ = _ := by ring
  have hfar : Tendsto (E*log) atTop (𝓝 0) := by
    have H := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at H
    apply squeeze_zero_norm' _ H
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have hp : 0<t := zero_lt_one.trans_le ht
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<E t from exp_pos _),abs_of_nonneg (log_nonneg ht)]
    rw [mul_comm];exact mul_le_mul (le_trans (log_le_sub_one_of_pos hp) (by linarith)) (wt_upper hb.le hp) (exp_pos _).le hp.le
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hEder (fun t ht => hasDerivAt_log (show 0<t from ht).ne') hLE hU hnear hfar
  have hUd : (∫t in Ioi 0,U t*log t)=(∫t in Ioi 0,b/t^2*J t)-(∫t in Ioi 0,J t) := by
    rw [←integral_sub hI hJ];apply setIntegral_congr_fun measurableSet_Ioi
    intro t _;change (-1+b/t^2)*E t*log t=b/t^2*(E t*log t)-E t*log t;ring
  rw [hUd,hie,show (∫t in Ioi 0, g t)=log b*(∫ t in Ioi 0,E t)-(∫t in Ioi 0,J t) by
    unfold g;rw [integral_sub (hE.const_mul _) hJ,integral_const_mul]] at hibp
  rw [(resonant_slope_integral hb).2.deriv]
  have hP : modeProfile 1 b=∫t in Ioi 0,E t := by simp [modeProfile,E,eweight]
  rw [hP];change -(∫t in Ioi 0, E t/t)=_
  simp only [←div_eq_mul_inv,sub_self] at hibp
  linarith

private theorem weighted_log_limit :
    Tendsto (fun b => ∫ t in Ioi 0,elogr b t) (𝓝[>] (0:ℝ)) (𝓝 (-eulerMascheroniConstant)) := by
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (l:=𝓝[>](0:ℝ))
    (F:=elogr) (f:=fun t=>log t*exp (-t)) (fun t : ℝ => ‖log t*exp (-t)‖)
    (Eventually.of_forall (fun b=> (show Measurable (elogr b) by unfold elogr eweight;fun_prop).aestronglyMeasurable)) (by
      filter_upwards [self_mem_nhdsWithin] with b hb
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using elog_norm (le_of_lt hb) ht)
    elog_base_integrable.norm (Eventually.of_forall (fun t=>by
      have he : elogr 0 t=log t*exp (-t) := by simp [elogr,eweight,mul_comm]
      rw [←he];exact (show Continuous (fun b=>elogr b t) by unfold elogr eweight;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  simpa only [eulerMascheroniConstant_eq_neg_integral_log,neg_neg] using H

/-- The source-trace error dies even when one extra radial logarithm multiplies it. -/
theorem resonant_profile_log_error :
    Tendsto (fun b:ℝ => (modeProfile 1 b-1)*log b) (𝓝[>] 0) (𝓝 0) := by
  have hroot := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1/2 by norm_num)
  have H := ((integer_profile_tower 0).mul (hroot.mul hroot))
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with b hb hl
  have hp : 0<b := hb
  simp only [Nat.cast_zero,add_zero,rpow_one,counterPolynomial,eval_one]
  have h : b^(1/2:ℝ)*b^(1/2:ℝ)=b := by rw [←rpow_add hp];norm_num
  field_simp[hp.ne',ne_of_lt hl];rw [pow_two,h]

/-- At integer order one, the scheme-fixed finite slope is exactly 2γ. -/
theorem resonant_slope_constant :
    Tendsto (fun b:ℝ => deriv (modeProfile 1) b-log b) (𝓝[>] 0) (𝓝 (2*eulerMascheroniConstant)) := by
  have hsmall := resonant_profile_log_error
  have H := hsmall.sub (weighted_log_limit.const_mul 2)
  have hc : (0:ℝ)-2*(-eulerMascheroniConstant)=2*eulerMascheroniConstant := by ring
  rw [←hc];apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [schwinger_log_identity hb];ring

private theorem base_finite :
    Tendsto (fun b:ℝ => (modeProfile 1 b-1-b*log b)/b) (𝓝[>] 0) (𝓝 (2*eulerMascheroniConstant-1)) := by
  have hu : ∀ᶠ b:ℝ in 𝓝[>] 0, 0<b := self_mem_nhdsWithin
  have hF (b : ℝ) (hb : 0<b) : HasDerivAt (fun t:ℝ => modeProfile 1 t-1-t*log t) (deriv (modeProfile 1) b-log b-1) b := by
    apply (((resonant_profile_differentiable hb).hasDerivAt.sub_const 1).sub ((hasDerivAt_id b).mul (hasDerivAt_log hb.ne'))).congr_deriv
    simp [hb.ne'];ring
  have hG0 : Tendsto (fun b:ℝ=>b) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero := ((modeProfile_boundary zero_lt_one).sub_const 1).sub (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
  have hF0 : Tendsto (fun b:ℝ => modeProfile 1 b-1-b*log b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,sub_zero,rpow_one,mul_comm] using hzero
  apply HasDerivAt.lhopital_zero_nhdsGT (hu.mono (fun b hb=>hF b hb)) (Eventually.of_forall (fun b=>hasDerivAt_id b))
    (Eventually.of_forall (fun _=>(by norm_num : (1:ℝ)≠0))) hF0 hG0
  simpa only [div_one] using resonant_slope_constant.sub_const 1

/-- Full field finite part in its fixed radial scheme at each positive integer
resonance m=n+1: P_n + c_n b^m(log b + 2γ − H_m) + o(b^m). -/
theorem integer_profile_finite_part (n : ℕ) :
    Tendsto (fun b:ℝ => (modeProfile (1+n) b -(counterPolynomial 1 n).eval b -
      logCoefficient n*b^(1+(n:ℝ))*log b)/b^(1+(n:ℝ))) (𝓝[>] 0)
      (𝓝 (logCoefficient n*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ)))) := by
  induction n with
  | zero => simpa [counterPolynomial,logCoefficient,harmonic_succ] using base_finite
  | succ n ih =>
    let a := 1+(n:ℝ);let c:=logCoefficient n; let d:=logCoefficient (n+1)
    have ha : 0<a := by dsimp[a];positivity
    have hp : 0<a+1 := by linarith
    have hcast : 1+((n+1:ℕ):ℝ)=a+1 := by dsimp[a];push_cast;ring
    have hd : d= -c/(a*(a+1)) := by dsimp[d,c,a];rw [logCoefficient_step];ring
    rw [hcast]
    let F := fun b:ℝ => modeProfile (a+1) b -(counterPolynomial 1 (n+1)).eval b-d*b^(a+1)*log b
    let F' := fun b:ℝ => -(modeProfile a b-(counterPolynomial 1 n).eval b-c*b^a*log b)/a-d*b^a
    have hF (b:ℝ)(hb:0<b): HasDerivAt F (F' b) b := by
      apply (((modeProfile_succ_derivative ha hb).sub ((counterPolynomial 1 (n+1)).hasDerivAt b)).sub
        (((hasDerivAt_rpow_const (p:=a+1) (Or.inl hb.ne')).const_mul d).mul (hasDerivAt_log hb.ne'))).congr_deriv
      rw [counterPolynomial_derivative,eval_mul,eval_neg,eval_C,add_sub_cancel_right,rpow_add_one hb.ne']
      unfold F';change -modeProfile a b/a- -(a⁻¹)*(counterPolynomial 1 n).eval b -
        (d*((a+1)*b^a)*log b+d*(b^a*b)*b⁻¹)=_
      rw [hd];field_simp[ha.ne',hp.ne',hb.ne'];ring
    have hG (b : ℝ) (hb : 0<b) : HasDerivAt (fun b:ℝ=>b^(a+1)) ((a+1)*b^a) b := by
      simpa only [add_sub_cancel_right] using (hasDerivAt_rpow_const (p:=a+1) (Or.inl hb.ne'))
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have H := (modeProfile_boundary hp).sub (((counterPolynomial 1 (n+1)).hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [counterPolynomial_zero,sub_self] at H
      have Hz := H.sub ((tendsto_log_mul_rpow_nhdsGT_zero hp).const_mul d)
      simp only [mul_zero,sub_zero] at Hz
      apply Hz.congr (fun b=>by change _=modeProfile (a+1) b-(counterPolynomial 1 (n+1)).eval b-d*b^(a+1)*log b;ring)
    have hG0 : Tendsto (fun b:ℝ=>b^(a+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 (a+1) (.inr hp.le)).tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    have Hu := (((ih.const_mul (-a⁻¹)).sub_const d).div_const (a+1))
    have hc : (-a⁻¹*(c*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ)))-d)/(a+1)=d*(2*eulerMascheroniConstant-(harmonic ((n+1)+1):ℝ)) := by
      rw [harmonic_succ (n+1),hd];push_cast
      have hs : ((n:ℝ)+1+1) = a+1 := by dsimp[a];ring
      rw [hs];field_simp[ha.ne',hp.ne'];ring
    change Tendsto _ _ (𝓝 ((-a⁻¹*(c*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ)))-d)/(a+1))) at Hu
    rw [hc] at Hu
    have hfrac : Tendsto (fun b:ℝ => F' b/((a+1)*b^a)) (𝓝[>] 0) (𝓝 (d*(2*eulerMascheroniConstant-(harmonic ((n+1)+1):ℝ)))) := by
      apply Hu.congr'
      filter_upwards [self_mem_nhdsWithin] with b hb
      change ((-a⁻¹)*((modeProfile a b-(counterPolynomial 1 n).eval b-c*b^a*log b)/b^a)-d)/(a+1)=_
      unfold F';field_simp [(rpow_pos_of_pos (show 0<b from hb) a).ne',ha.ne',hp.ne']
    have hu : ∀ᶠ b:ℝ in 𝓝[>]0, 0<b := self_mem_nhdsWithin
    exact HasDerivAt.lhopital_zero_nhdsGT (hu.mono (fun b hb=>hF b hb)) (hu.mono (fun b hb=>hG b hb))
      (hu.mono (fun b hb => mul_ne_zero hp.ne' (rpow_pos_of_pos hb a).ne')) hF0 hG0 hfrac

private theorem base_raw_mode {ξ : E3} (hξ : ξ≠0) {z : ℝ} (hz:0<z) :
    renormalizedModeMomentum 1 0 ξ z=2*physicalFrequencySq ξ*deriv (modeProfile 1) (physicalFrequencySq ξ*z^2) := by
  have hw : 0<physicalFrequencySq ξ := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hct : localCounterField 1 0 ξ=fun t:ℝ => t^(3-(5/2:ℝ)) := by funext t; norm_num [localCounterField,counterPolynomial]
  have he : subtractedRadialResponse (5/2) (localCounterField 1 0 ξ) z=0 := by
    rw [hct,subtractedRadialResponse,(hasDerivAt_rpow_const (p:=3-(5/2:ℝ)) (Or.inl hz.ne')).deriv,rpow_sub hz (3-5/2) 1,rpow_one]
    field_simp [hz.ne'];ring
  unfold renormalizedModeMomentum
  norm_num only [Nat.cast_zero,add_zero,show 3/(2:ℝ)+1=5/2 by norm_num]
  rw [he,sub_zero,resonant_mode_cutoff_formula hξ hz,(resonant_slope_integral (mul_pos hw (sq_pos_of_pos hz))).2.deriv];ring

/-- Scheme-fixed finite response at each resonance. Its nonlocal coefficient
is 2m c_(m−1) w^m log w; the constant multiple of w^m is local and its
specific Euler/harmonic factor belongs to this radial subtraction prescription. -/
theorem canonical_integer_finite_part (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (fun z:ℝ => renormalizedModeMomentum 1 n ξ z-
      4*(1+(n:ℝ))*logCoefficient n*(physicalFrequencySq ξ)^(1+(n:ℝ))*log z) (𝓝[>] 0)
      (𝓝 (2*(1+(n:ℝ))*logCoefficient n*(physicalFrequencySq ξ)^(1+(n:ℝ))*
        (log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-(harmonic n:ℝ)))) := by
  let w:=physicalFrequencySq ξ
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have harg := frequency_cutoff_tendsto hw
  have hl (z : ℝ) (hz : 0<z) : log (w*z^2)=log w+2*log z := by
    rw [log_mul hw.ne' (sq_pos_of_pos hz).ne',log_pow];norm_num
  cases n with
  | zero =>
    norm_num [logCoefficient]
    have H := ((resonant_slope_constant.comp harg).add_const (log w)).const_mul (2*w)
    have hc : 2*w*(2*eulerMascheroniConstant+log w)=2*w*(log w+2*eulerMascheroniConstant) := by ring
    rw [←hc];apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [base_raw_mode hξ hz]
    change 2*w*(deriv (modeProfile 1) (w*z^2)-log (w*z^2)+log w) = 2*w*deriv (modeProfile 1) (w*z^2)-4*w*log z
    rw [hl z hz];ring
  | succ n =>
    let a:=1+(n:ℝ);let c:=logCoefficient n;let d:=logCoefficient (n+1)
    have ha : 0<a := by dsimp[a];positivity
    have hp : 0<a+1 := by linarith
    have hcast : 1+((n+1:ℕ):ℝ)=a+1 := by dsimp[a];push_cast;ring
    have hd : d= -c/(a*(a+1)) := by dsimp[d,c,a];rw [logCoefficient_step];ring
    have H := (((integer_profile_finite_part n).comp harg).add_const (c*log w)).const_mul (-2*w^(a+1)/a)
    have hc : (-2*w^(a+1)/a)*(c*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ))+c*log w)=
        2*(a+1)*d*w^(a+1)*(log w+2*eulerMascheroniConstant-(harmonic (n+1):ℝ)) := by rw [hd];field_simp[ha.ne',hp.ne'];ring
    rw [hcast,←hc];apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [raised_momentum_identity zero_lt_one hz n hξ]
    let r := modeProfile a (w*z^2)-(counterPolynomial 1 n).eval (w*z^2)
    change (-2*w^(a+1)/a)*((r-c*(w*z^2)^a*log (w*z^2))/(w*z^2)^a+c*log w)=
      (-2*w^(a+1)/a)*(r/(w*z^2)^a)-4*(a+1)*d*w^(a+1)*log z
    rw [hl z hz,hd];field_simp[ha.ne',hp.ne',(rpow_pos_of_pos (mul_pos hw (sq_pos_of_pos (show 0<z from hz))) a).ne'];ring

#print axioms canonical_integer_finite_part
end
end AdS4CFT3.Scalar
