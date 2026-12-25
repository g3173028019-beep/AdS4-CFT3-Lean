import AdS4CFT3.ThermalTipKernel

/-! The actual standard-quantization time-tip counterterm at Δ=2, and
the finite iπω term that remains after subtracting it. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def boostPhase (ω:ℂ)(t:ℝ):ℂ:=Complex.exp (I*ω*(t:ℂ))
lemma boost_zero (ω:ℂ):boostPhase ω 0=1:=by simp[boostPhase]
lemma boost_deriv (ω:ℂ)(t:ℝ):HasDerivAt (boostPhase ω) (I*ω*boostPhase ω t) t:=by
  have O:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=by simpa using (hasDerivAt_id t).ofReal_comp
  exact ((O.const_mul (I*ω)).cexp).congr_deriv (by unfold boostPhase;ring)
lemma boost_norm {ω:ℂ}(hω:0≤ω.im){t:ℝ}(ht:0≤t):‖boostPhase ω t‖≤1:=by
  rw[boostPhase,Complex.norm_exp,Real.exp_le_one_iff];simp only[Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,zero_sub];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht
lemma boost_lipschitz {ω:ℂ}(hω:0≤ω.im){t:ℝ}(ht:0≤t):‖boostPhase ω t-1‖≤‖ω‖*t:=by
  have D:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=t) (f':=fun x=>I*ω*boostPhase ω x) (fun x _=>(boost_deriv ω x).hasDerivWithinAt)
    (C:=‖ω‖) (fun x hx=>by rw[norm_mul,norm_mul,Complex.norm_I,one_mul];exact mul_le_of_le_one_right (norm_nonneg _) (boost_norm hω hx.1)) t ⟨ht,le_rfl⟩
  simpa only[boost_zero,sub_zero] using D

lemma joint_tip_bound {σ t:ℝ}(h:σ∈Ioo 0 Real.pi)(ht:0<t):tipPoisson σ t≤1/Real.sinh t:=by
  have P:=tip_den_pos h t;have S:=Real.sinh_pos_iff.mpr ht
  unfold tipPoisson;apply (div_le_div_iff₀ P S).mpr;rw[one_mul]
  apply (sq_le_sq₀ (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).le S.le) P.le).mp
  have A:Real.sinh t^2=Real.cosh t^2-1:=by linarith [Real.cosh_sq_sub_sinh_sq t]
  have B:Real.sin σ^2=1-Real.cos σ^2:=by linarith [Real.sin_sq_add_cos_sq σ]
  rw[mul_pow,A,B];nlinarith only[sq_nonneg (1+Real.cosh t*Real.cos σ)]
def tailGap :ℝ:=1-Real.exp (-2)
lemma tailGap_pos :0<tailGap:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
lemma large_sinh_inv {t:ℝ}(ht:1≤t):1/Real.sinh t≤(2/tailGap)*Real.exp (-t):=by
  have E:Real.sinh t=Real.exp t*(1-Real.exp (-2*t))/2:=by rw[Real.sinh_eq,mul_sub,mul_one,←Real.exp_add,show t+ -2*t= -t by ring]
  have L:tailGap≤1-Real.exp (-2*t):=by unfold tailGap;apply sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
  have S:=Real.sinh_pos_iff.mpr (show 0<t by linarith)
  rw[Real.exp_neg];apply (div_le_iff₀ S).mpr;rw[E];field_simp[tailGap_pos.ne',(Real.exp_pos t).ne'];apply (one_le_div tailGap_pos).mpr;simpa only[neg_mul] using L

def tipBound (ω:ℂ)(t:ℝ):ℝ:=(Ioc (0:ℝ) 1).indicator (fun _=>‖ω‖) t+4/tailGap*Real.exp (-t)
lemma tipBound_int (ω:ℂ):IntegrableOn (tipBound ω) (Ioi 0):=by
  have A:Integrable ((Ioc (0:ℝ) 1).indicator (fun _=>‖ω‖)):=by rw[integrable_indicator_iff measurableSet_Ioc];exact integrableOn_const (by simp)
  have B:IntegrableOn (fun t:ℝ=>Real.exp (-t)) (Ioi 0):=by simpa only[neg_one_mul] using integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) 0
  exact A.integrableOn.add (B.const_mul _)

lemma boost_error_estimate {σ t:ℝ}{ω:ℂ}(h:σ∈Ioo 0 Real.pi)(hω:0≤ω.im)(ht:0<t):
    ‖(boostPhase ω t-1)*Complex.ofReal (tipPoisson σ t)‖≤tipBound ω t:=by
  rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tipPoisson_nonneg h t)];unfold tipBound
  have W:=joint_tip_bound h ht
  by_cases H:t≤1
  · rw[indicator_of_mem (show t∈Ioc (0:ℝ) 1 from ⟨ht,H⟩)]
    have J:t*(1/Real.sinh t)≤1:=by rw[←div_eq_mul_one_div];apply (div_le_one (Real.sinh_pos_iff.mpr ht)).mpr;exact Real.self_le_sinh_iff.mpr ht.le
    calc _≤(‖ω‖*t)*(1/Real.sinh t):=mul_le_mul (boost_lipschitz hω ht.le) W (tipPoisson_nonneg h _) (by positivity)
         _≤‖ω‖:=by rw[mul_assoc];exact mul_le_of_le_one_right (norm_nonneg _) J
         _≤_:=le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) tailGap_pos.le) (Real.exp_pos _).le)
  · rw[indicator_of_notMem (show t∉Ioc (0:ℝ) 1 from fun h=>H h.2),zero_add]
    have N:‖boostPhase ω t-1‖≤2:=by apply (norm_sub_le _ _).trans;simp only[norm_one];linarith [boost_norm hω ht.le]
    have V:=W.trans (large_sinh_inv (le_of_not_ge H))
    calc _≤2*((2/tailGap)*Real.exp (-t)):=mul_le_mul N V (tipPoisson_nonneg h t) (by norm_num)
         _=_:=by ring

lemma tipPoisson_fixed_edge {t:ℝ}(ht:0<t):Tendsto (fun σ=>tipPoisson σ t) (𝓝[<] Real.pi) (𝓝 0):=by
  have N:Real.cosh t+Real.cos Real.pi≠0:=by rw[Real.cos_pi];linarith [Real.one_lt_cosh.mpr ht.ne']
  have C:ContinuousAt (fun σ=>tipPoisson σ t) Real.pi:=Real.continuous_sin.continuousAt.div (continuousAt_const.add Real.continuous_cos.continuousAt) N
  simpa only[tipPoisson,Real.sin_pi,zero_div] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio Real.pi))

/-- The normalized temporal Poisson kernel collapses to πδ(t=0⁺), tested
against the future boost phase throughout the upper frequency half-plane. -/
theorem temporal_delta_fourier {ω:ℂ}(hω:0≤ω.im):
    Tendsto (fun σ=>∫t in Ioi (0:ℝ),boostPhase ω t*Complex.ofReal (tipPoisson σ t)) (𝓝[<] Real.pi) (𝓝 (Real.pi:ℂ)):=by
  let e:=fun σ t=>(boostPhase ω t-1)*Complex.ofReal (tipPoisson σ t)
  have J:Tendsto (fun σ=>∫t in Ioi (0:ℝ),e σ t) (𝓝[<] Real.pi) (𝓝 (∫_ in Ioi (0:ℝ),(0:ℂ))):=by
    apply tendsto_integral_filter_of_dominated_convergence (tipBound ω) _ _ (tipBound_int ω)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have L:=Complex.continuous_ofReal.continuousAt.tendsto.comp (tipPoisson_fixed_edge ht)
      change Tendsto (fun σ:ℝ=>Complex.ofReal (tipPoisson σ t)) (𝓝[<] Real.pi) (𝓝 ((0:ℝ):ℂ)) at L
      rw[Complex.ofReal_zero] at L;simpa only[e,mul_zero] using L.const_mul (boostPhase ω t-1)
    · filter_upwards with σ;apply Measurable.aestronglyMeasurable;unfold e boostPhase tipPoisson;fun_prop
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ h;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using boost_error_estimate h hω ht
  rw[integral_zero] at J
  have S:Tendsto (fun σ:ℝ=>(σ:ℂ)) (𝓝[<] Real.pi) (𝓝 (Real.pi:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have R:=J.add S;rw[zero_add] at R;apply R.congr';filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ h
  have P:=tip_poisson_mass h
  have E:IntegrableOn (e σ) (Ioi 0):=by
    apply (tipBound_int ω).mono' (by apply Measurable.aestronglyMeasurable;unfold e boostPhase tipPoisson;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using boost_error_estimate h hω ht
  have Z:(∫t in Ioi (0:ℝ),Complex.ofReal (tipPoisson σ t))=(σ:ℂ):=by rw[complex_integral_real,P.2]
  have PP:IntegrableOn (fun t:ℝ=>Complex.ofReal (tipPoisson σ t)) (Ioi 0):=P.1.ofReal
  rw[←Z];calc _=∫t in Ioi (0:ℝ),e σ t+Complex.ofReal (tipPoisson σ t):=(integral_add E PP).symm
              _=_:=by apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;unfold e;ring

lemma boosted_tip_int {σ:ℝ}{ω:ℂ}(h:σ∈Ioo 0 Real.pi)(hω:0≤ω.im){g:ℝ→ℝ}(M:Measurable g)(hg:IntegrableOn g (Ioi 0)):
    IntegrableOn (fun t=>boostPhase ω t*Complex.ofReal (g t)) (Ioi 0):=by
  apply hg.norm.mono' (by apply Measurable.aestronglyMeasurable;unfold boostPhase;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;rw[norm_mul,Complex.norm_real];exact mul_le_of_le_one_left (norm_nonneg _) (boost_norm hω (le_of_lt ht))

lemma contact_finite {σ:ℝ}{ω:ℂ}(h:σ∈Ioo 0 Real.pi)(hω:0≤ω.im):
    (∫t in Ioi (0:ℝ),boostPhase ω t*Complex.ofReal (tipOrigin σ t))-(Real.tan (σ/2):ℂ)=
    I*ω*(∫t in Ioi (0:ℝ),boostPhase ω t*Complex.ofReal (tipPoisson σ t)):=by
  let g:=fun t=>boostPhase ω t*Complex.ofReal (tipPoisson σ t)
  let k:=fun t=>boostPhase ω t*Complex.ofReal (tipOrigin σ t)
  have GI:IntegrableOn g (Ioi 0):=boosted_tip_int h hω (by unfold tipPoisson;fun_prop) (tip_poisson_mass h).1
  have KI:IntegrableOn k (Ioi 0):=boosted_tip_int h hω (by unfold tipOrigin cauchyWindow coneCenter coneWidth;fun_prop) (tip_origin_mass h).1
  have D(t:ℝ):HasDerivAt g (I*ω*g t-k t) t:=by
    apply ((boost_deriv ω t).mul (tipPoisson_deriv h t).ofReal_comp).congr_deriv;unfold g k;push_cast;ring
  have L:Tendsto g atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (tipPoisson_top σ)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht;unfold g;rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tipPoisson_nonneg h t)];exact mul_le_of_le_one_left (tipPoisson_nonneg h t) (boost_norm hω ht)
  have Q:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun t _=>D t) ((GI.const_mul (I*ω)).sub KI) L
  rw[integral_sub (GI.const_mul (I*ω)) KI,integral_const_mul] at Q
  change I*ω*(∫t in Ioi (0:ℝ),g t)-(∫t in Ioi (0:ℝ),k t)=0-g 0 at Q
  rw[show g 0=(Real.tan (σ/2):ℂ) by unfold g;rw[boost_zero,one_mul,tipPoisson_at_zero h]] at Q
  change (∫t in Ioi (0:ℝ),k t)-_ = I*ω*∫t in Ioi (0:ℝ),g t;linear_combination -Q

/-- Exact local subtraction tan(σ/2) and remaining universal finite iπω.
An extra finite local counterterm would be a different prescription. -/
theorem renormalized_tip {ω:ℂ}(hω:0≤ω.im):
    Tendsto (fun σ=>(∫t in Ioi (0:ℝ),boostPhase ω t*Complex.ofReal (tipOrigin σ t))-(Real.tan (σ/2):ℂ)) (𝓝[<] Real.pi) (𝓝 (I*ω*(Real.pi:ℂ))):=by
  apply ((temporal_delta_fourier hω).const_mul (I*ω)).congr'
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ h using (contact_finite h hω).symm

#print axioms temporal_delta_fourier
#print axioms renormalized_tip
end
end AdS4CFT3.Scalar.Thermal
