import AdS4CFT3.ScalarRobinSpacetime
import AdS4CFT3.ScalarRobinWightman
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact high-energy constant and sharp contact threshold. In particular
a totalized undefined Bochner integral at τ=0 is never interpreted as a
physical finite variance. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

def energyWeight (s f c q E:ℝ):ℝ:=density s f c (E^2-q)
def highEnergy (s c:ℝ):ℝ:=sin (π*s)/(π*c)
theorem highEnergy_pos {s c:ℝ}(hs:0<s)(ht:s<1)(hc:0<c):0<highEnergy s c:=
  div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs) (mul_lt_of_lt_one_right pi_pos ht)) (mul_pos pi_pos hc)

private def scaledWeight (s f c:ℝ)(z:ℝ×ℝ):ℝ:=
  c*z.2*sin (π*s)/(π*((f*z.1+c*z.2*cos (π*s))^2+(c*z.2*sin (π*s))^2))

/-- The actual angular-frequency Wightman density has E^(−2s) tail and
coefficient sin(πs)/(π c), independent of f and spatial momentum. -/
theorem spectrum_tail {s c:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(f q:ℝ):
    Tendsto (fun E:ℝ=>E^(2*s)*energyWeight s f c q E) atTop (𝓝 (highEnergy s c)) := by
  let C:=cos (π*s);let S:=sin (π*s)
  have trig:S^2+C^2=1:=sin_sq_add_cos_sq _
  have SD:π*((f*0+c*1*C)^2+(c*1*S)^2)=π*c^2:=by linear_combination π*c^2*trig
  have hD:π*((f*0+c*1*C)^2+(c*1*S)^2)≠0:=SD.trans_ne (by positivity)
  let U:=fun E:ℝ=>1-q*E^(-(2:ℝ))
  have Hu:Tendsto U atTop (𝓝 1):=by simpa only[U,mul_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=q)).mul (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)))
  have Hs:Tendsto (fun E:ℝ=>(U E)^s) atTop (𝓝 1):=by simpa only[one_rpow,Function.comp_def] using (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp Hu
  have H:Tendsto (fun E:ℝ=>(E^(-(2*s)),(U E)^s)) atTop (𝓝 (0,1)) :=
    (tendsto_rpow_neg_atTop (by positivity :0<2*s)).prodMk_nhds Hs
  have hNum:Continuous (fun z:ℝ×ℝ=>c*z.2*S):=by fun_prop
  have hDen:Continuous (fun z:ℝ×ℝ=>π*((f*z.1+c*z.2*C)^2+(c*z.2*S)^2)):=by fun_prop
  have hcont:ContinuousAt (scaledWeight s f c) (0,1):=hNum.continuousAt.div hDen.continuousAt hD
  have eval:scaledWeight s f c (0,1)=highEnergy s c:=by
    change c*1*S/(π*((f*0+c*1*C)^2+(c*1*S)^2))=S/(π*c);rw[SD];field_simp
  rw[←eval];apply (hcont.tendsto.comp H).congr'
  filter_upwards [eventually_gt_atTop (max (√(|q|+1)) 1)] with E hE
  have hE0:0<E:=by linarith[(le_max_right (√(|q|+1)) (1:ℝ))]
  have hEq:q<E^2:=by
    have he':√(|q|+1)<E:=(le_max_left _ _).trans_lt hE
    have hSq: (√(|q|+1))^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg _) hE0.le).mpr he'
    rw[sq_sqrt (by positivity)] at hSq;linarith[le_abs_self q]
  have hUid:U E=(E^2-q)/(E^2):=by unfold U;rw[rpow_neg hE0.le,rpow_two];field_simp
  have hfac:(E^2-q)^s=E^(2*s)*(U E)^s:=by
    rw[hUid,Real.div_rpow (sub_pos.mpr hEq).le (sq_nonneg _)]
    have hpow:(E^2)^s=E^(2*s):=by rw[←rpow_two,←rpow_mul hE0.le]
    rw[hpow];field_simp [ne_of_gt (rpow_pos_of_pos hE0 (2*s))]
  let X:=E^(2*s);let Y:=(U E)^s;have hx:X≠0:=(rpow_pos_of_pos hE0 _).ne'
  change c*Y*S/(π*((f*(E^(-(2*s)))+c*Y*C)^2+(c*Y*S)^2))=
    X*(c*(E^2-q)^s*S/(π*((f+c*(E^2-q)^s*C)^2+(c*(E^2-q)^s*S)^2)))
  rw[hfac,rpow_neg hE0.le];change c*Y*S/(π*((f*X⁻¹+c*Y*C)^2+(c*Y*S)^2))=X*(c*(X*Y)*S/(π*((f+c*(X*Y)*C)^2+(c*(X*Y)*S)^2)))
  have HD:π*((f+c*(X*Y)*C)^2+(c*(X*Y)*S)^2)= X^2*(π*((f*X⁻¹+c*Y*C)^2+(c*Y*S)^2)):=by field_simp
  rw[HD];rw[div_mul_eq_div_div];field_simp

private theorem em (s f c q:ℝ):Measurable (energyWeight s f c q):=
  (density_measurable s f c).comp (show Measurable (fun E:ℝ=>E^2-q) by fun_prop)
private theorem en {s c q E:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(hq:0≤q)(hE:√q<E)(f:ℝ):0<energyWeight s f c q E:=by
  apply density_pos hs ht hc _ f;apply sub_pos.mpr
  have H: (√q)^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg _) ((sqrt_nonneg q).trans hE.le)).mpr hE
  rwa[sq_sqrt hq] at H

/-- Absolute convergence of the equal-time energy spectral measure is
equivalent to s>1/2. Includes q=0 and endpoint s=1/2. -/
theorem equal_energy_integrable_iff {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q):
    IntegrableOn (energyWeight s f c q) (Ioi (√q)) ↔ 1/2<s := by
  let D:=energyWeight s f c q;let K:=highEnergy s c;have hK:0<K:=highEnergy_pos hs ht hc
  have H:=spectrum_tail hs ht hc f q
  obtain ⟨N,hN⟩:=eventually_atTop.1 (((tendsto_order.1 H).1 (K/2) (by change K/2<K;linarith)).and ((tendsto_order.1 H).2 (2*K) (by change K<2*K;linarith)))
  let T:=max N (√q+1);have hT:√q<T:=lt_of_lt_of_le (by linarith) (le_max_right N (√q+1))
  have hT0:0<T:=(sqrt_nonneg q).trans_lt hT
  have bounds (x:ℝ)(hx:T<x):K/2*x^(-(2*s))≤D x ∧ D x≤(2*K)*x^(-(2*s)):=by
    have hx0:=hT0.trans hx;have hxp:=rpow_pos_of_pos hx0 (2*s)
    obtain ⟨h1,h2⟩:=hN x ((le_max_left _ _).trans hx.le)
    rw[rpow_neg hx0.le,←div_eq_mul_inv,←div_eq_mul_inv]
    exact ⟨(div_le_iff₀ hxp).2 (by change K/2≤D x*x^(2*s); rw[mul_comm];exact h1.le),
      (le_div_iff₀ hxp).2 (by change D x*x^(2*s)≤2*K;rw[mul_comm];exact h2.le)⟩
  constructor
  · intro hI
    have hi:IntegrableOn D (Ioi T):=hI.mono_set (Ioi_subset_Ioi hT.le)
    have hp:IntegrableOn (fun x:ℝ=>x^(-(2*s))) (Ioi T):=by
      apply (hi.const_mul ((K/2)⁻¹)).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      rw[Real.norm_of_nonneg (rpow_nonneg (hT0.trans hx).le _)]
      have hb:=(bounds x hx).1
      calc
        _ = (K/2)⁻¹*(K/2*x^(-(2*s))) := by field_simp [hK.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    have hlt:=(integrableOn_Ioi_rpow_iff hT0).mp hp;linarith
  · intro h
    have hI:IntegrableOn D (Ioi T):=by
      apply ((integrableOn_Ioi_rpow_of_lt (by linarith : -(2*s)< -1) hT0).const_mul (2*K)).mono' (em _ _ _ _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      rw[Real.norm_of_nonneg (en hs ht hc hq (hT.trans hx) f).le];exact (bounds x hx).2
    have hL:IntegrableOn D (Ioc (√q) T):=by
      apply (integrableOn_const (C:=peak s f) (s:=Ioc (√q) T) (μ:=volume) (by finiteness)).mono' (em _ _ _ _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      rw[Real.norm_of_nonneg (en hs ht hc hq hx.1 f).le]
      apply density_le_peak hs ht hf hc;apply sub_pos.mpr
      have hh: (√q)^2<x^2:=(sq_lt_sq₀ (sqrt_nonneg _) ((sqrt_nonneg q).trans hx.1.le)).mpr hx.1
      rwa[sq_sqrt hq] at hh
    rw[←Ioc_union_Ioi_eq_Ioi hT.le,integrableOn_union];exact ⟨hL,hI⟩

private theorem weight_kernel {s f c q ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(he:0<ε):
    timeKernel s f c q ε=∫E in Ioi (√q),energyWeight s f c q E*exp (-E*ε):=
  (positive_energy_Laplace hs ht hf hc hq he).2

/-- Genuine finite limit precisely on the locally integrable side. -/
theorem finite_equal_time {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(h:1/2<s):
    Tendsto (timeKernel s f c q) (𝓝[>]0) (𝓝 (∫E in Ioi (√q),energyWeight s f c q E)) := by
  let D:=energyWeight s f c q
  have hi:IntegrableOn D (Ioi (√q)) :=(equal_energy_integrable_iff hs ht hf hc hq).2 h
  have hh:Tendsto (fun ε=>∫E in Ioi (√q),D E*exp (-E*ε)) (𝓝[>]0) (𝓝 (∫E in Ioi (√q),D E)):=by
    apply tendsto_integral_filter_of_dominated_convergence D
    · exact Eventually.of_forall (fun ε=>((em s f c q).mul (by fun_prop : Measurable (fun E:ℝ=>exp (-E*ε)))).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
      have hpos:=en hs ht hc hq hE f;have he0:0<E:=(sqrt_nonneg q).trans_lt hE
      rw[Real.norm_of_nonneg (mul_nonneg hpos.le (exp_pos _).le)]
      exact mul_le_of_le_one_right hpos.le (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he0.le) he.le))
    · exact hi
    · apply Eventually.of_forall;intro E
      have hcont:Continuous (fun ε:ℝ=>D E*exp (-E*ε)):=by fun_prop
      simpa only[mul_zero,exp_zero,mul_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hh.congr';filter_upwards [self_mem_nhdsWithin] with ε he;exact (weight_kernel hs ht hf hc hq he).symm

/-- Divergent sharp-time variance rather than an arbitrary zero assigned by
the totalized Bochner convention: the real kernel really tends to +∞. -/
theorem divergent_equal_time {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(h:s≤1/2):
    Tendsto (timeKernel s f c q) (𝓝[>]0) atTop := by
  let D:=energyWeight s f c q;let μ:=volume.restrict (Ioi (√q))
  have hE:∀ᵐ E ∂μ,√q<E:=ae_restrict_mem measurableSet_Ioi
  have hN:0≤ᵐ[μ] D:=hE.mono (fun E he=>(en hs ht hc hq he f).le)
  have hNF:¬HasFiniteIntegral D μ:=by
    intro H;exact (not_lt.mpr h) ((equal_energy_integrable_iff hs ht hf hc hq).1 ⟨(em _ _ _ _).aestronglyMeasurable,H⟩)
  have top:(∫⁻E,ENNReal.ofReal (D E) ∂μ)=⊤:=by
    by_contra hne;exact hNF ((hasFiniteIntegral_iff_ofReal hN).mpr (lt_top_iff_ne_top.mpr hne))
  let e:=fun n:ℕ=>1/((n:ℝ)+1)
  have he(n:ℕ):0<e n:=by unfold e;positivity
  have he0:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let F:=fun n:ℕ=>fun E:ℝ=>D E*exp (-E*e n)
  have hI(n:ℕ):Integrable (F n) μ:=(positive_energy_Laplace hs ht hf hc hq (he n)).1
  have hF(n:ℕ):0≤ᵐ[μ] F n:=hN.mono (fun E hp=>mul_nonneg hp (exp_pos _).le)
  have hM:∀ᵐ E ∂μ,Monotone (fun n:ℕ=>ENNReal.ofReal (F n E)):=by
    filter_upwards [hE,hN] with E hEn hd;have hpos:0≤E:=(sqrt_nonneg q).trans hEn.le
    intro i j hij;apply ENNReal.ofReal_le_ofReal;apply mul_le_mul_of_nonneg_left _ hd
    apply exp_le_exp.mpr;apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hpos)
    unfold e;exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim:∀ᵐ E ∂μ,Tendsto (fun n:ℕ=>ENNReal.ofReal (F n E)) atTop (𝓝 (ENNReal.ofReal (D E))):=by
    apply Eventually.of_forall;intro E
    have HH:Continuous (fun r:ℝ=>ENNReal.ofReal (D E*exp (-E*r))):=ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun r:ℝ=>D E*exp (-E*r)))
    simpa only[F,Function.comp_def,mul_zero,exp_zero,mul_one] using (HH.tendsto 0).comp he0
  have H:=lintegral_tendsto_of_tendsto_of_monotone (fun n=>(hI n).aemeasurable.ennreal_ofReal) hM hlim
  rw[top] at H
  have Hseq:Tendsto (fun n=>timeKernel s f c q (e n)) atTop atTop:=by
    apply ENNReal.tendsto_ofReal_nhds_top.mp;apply H.congr;intro n
    rw[weight_kernel hs ht hf hc hq (he n)];exact (ofReal_integral_eq_lintegral_ofReal (hI n) (hF n)).symm
  apply tendsto_atTop.2;intro R
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_atTop.1 Hseq) R)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (he N))] with ε he' heN
  apply (hN N le_rfl).trans
  rw[weight_kernel hs ht hf hc hq (he N),weight_kernel hs ht hf hc hq he']
  apply integral_mono_ae (hI N) (positive_energy_Laplace hs ht hf hc hq he').1
  filter_upwards [hE,hF N] with E hE' _
  apply mul_le_mul_of_nonneg_left _ (en hs ht hc hq hE' f).le
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left heN.le (neg_nonpos.mpr ((sqrt_nonneg q).trans hE'.le)))

#print axioms spectrum_tail
#print axioms equal_energy_integrable_iff
#print axioms divergent_equal_time
end
end AdS4CFT3.Scalar.RobinSpectral
