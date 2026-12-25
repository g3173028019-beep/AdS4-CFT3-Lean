import AdS4CFT3.ScalarRobinShortTime
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-! The m²L²=−2 mixed scalar (s=1/2): exact logarithmic coincident-time
term AND a finite subtraction, with its scheme dependence. This is the
dimension-one alternate endpoint specialization, at finite double-trace
coupling, not an assertion of an interacting ABJM correlator. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

def logCoefficient (c:ℝ):ℝ:=1/(π*c)
def refWeight (E:ℝ):ℝ:=(1-exp (-E))/E
def logRemainder (f c q E:ℝ):ℝ:=energyCut (1/2) f c q E-logCoefficient c*refWeight E

private theorem ref_bounds {E:ℝ}(he:0<E):0≤refWeight E ∧ refWeight E≤1:=by
  constructor
  · exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr he.le))) he.le
  · apply (div_le_iff₀ he).2;linarith[add_one_le_exp (-E)]

private theorem half_formula {c q E:ℝ}(hc:0<c)(hE:√q<E)(f:ℝ):
    energyCut (1/2) f c q E=logCoefficient c*(√(E^2-q)/((E^2-q)+(f/c)^2)) := by
  have hQ:0≤E^2-q:=by
    by_cases hq:0≤q
    · have H:(√q)^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg q) ((sqrt_nonneg q).trans hE.le)).mpr hE
      rw[sq_sqrt hq] at H;linarith
    · linarith[sq_nonneg E]
  unfold energyCut;rw[indicator_of_mem (show E∈Ioi (√q) from hE)]
  unfold energyWeight density cutReal cutImag logCoefficient
  rw[show π*(1/2)=π/2 by ring,cos_pi_div_two,sin_pi_div_two,←sqrt_eq_rpow];simp only[mul_zero,add_zero,mul_one,mul_pow,sq_sqrt hQ]
  field_simp;ring

private theorem large_bound {f c q E:ℝ}(hf:0<f)(hc:0<c)(hq:0≤q)(hE:√(2*q+1)<E):
    |energyCut (1/2) f c q E-logCoefficient c/E|≤2*logCoefficient c*(q+(f/c)^2)/E^3 := by
  have hE0:0<E:=(sqrt_nonneg _).trans_lt hE
  have hQ:2*q+1<E^2:=by
    have H: (√(2*q+1))^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg _) hE0.le).mpr hE
    rwa[sq_sqrt (by positivity)] at H
  have hx:√q<E:=(sqrt_le_sqrt (by linarith)).trans_lt hE
  let a:=f/c;let r:=√(E^2-q);let d:=E^2-q+a^2;let k:=logCoefficient c
  have hK:0<k:=one_div_pos.mpr (mul_pos pi_pos hc)
  have hr:r^2=E^2-q:=sq_sqrt (by linarith)
  have hr0:0≤r:=sqrt_nonneg _
  have hrel:r≤E:=(sq_le_sq₀ hr0 hE0.le).mp (by rw[hr];linarith)
  have hD:d>0:=by unfold d;linarith[sq_nonneg a]
  have hL:E^2≤2*d:=by unfold d;linarith[sq_nonneg a]
  have hab:|E*r-d|≤q+a^2:=by
    apply abs_le.mpr;constructor
    · unfold d;nlinarith[mul_nonneg hr0 (sub_nonneg.mpr hrel)]
    · unfold d;nlinarith[mul_nonneg hE0.le (sub_nonneg.mpr hrel)]
  rw[half_formula hc hx];change |k*(r/d)-k/E|≤2*k*(q+a^2)/E^3
  have he:k*(r/d)-k/E=k*(E*r-d)/(E*d):=by field_simp
  rw[he,abs_div,abs_mul,abs_of_pos hK,abs_of_pos (mul_pos hE0 hD)]
  calc
    _ ≤ k*(q+a^2)/(E*d) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hK.le) (mul_pos hE0 hD).le
    _ ≤ _ := by
      apply (div_le_div_iff₀ (mul_pos hE0 hD) (pow_pos hE0 _)).2
      have hh:=mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hK.le (add_nonneg hq (sq_nonneg a))) hE0.le)
      linear_combination hh

private theorem ref_meas:Measurable refWeight:=by unfold refWeight;fun_prop
private theorem rem_meas (f c q:ℝ):Measurable (logRemainder f c q):=
  (energyCut_meas _ _ _ _).sub (measurable_const.mul ref_meas)

theorem finite_log_remainder {f c q:ℝ}(hf:0<f)(hc:0<c)(hq:0≤q):
    IntegrableOn (logRemainder f c q) (Ioi 0) := by
  let T:=max 1 (√(2*q+1));let k:=logCoefficient c
  have hT:0<T:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk:0<k:=one_div_pos.mpr (mul_pos pi_pos hc)
  have hP:=peak_pos (s:=1/2) (by norm_num) (by norm_num) hf
  have hnear:IntegrableOn (logRemainder f c q) (Ioc 0 T):=by
    apply (integrableOn_const (C:=peak (1/2) f+k) (s:=Ioc (0:ℝ) T) (μ:=volume) (by finiteness)).mono' (rem_meas _ _ _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with E hE
    have hD:0≤energyCut (1/2) f c q E ∧ energyCut (1/2) f c q E≤peak (1/2) f:=by
      by_cases H:E∈Ioi (√q)
      · have heq:0<E^2-q:=by
          have h:(√q)^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg _) hE.1.le).mpr H
          rwa[sq_sqrt hq,←sub_pos] at h
        rw[energyCut,indicator_of_mem H];exact ⟨(density_pos (by norm_num) (by norm_num) hc heq f).le,density_le_peak (by norm_num) (by norm_num) hf hc heq⟩
      · simp only[energyCut,indicator_of_notMem H];exact ⟨le_refl _,hP.le⟩
    have hr:=ref_bounds hE.1
    change |energyCut (1/2) f c q E-k*refWeight E|≤_
    calc
      _ ≤ |energyCut (1/2) f c q E|+|k*refWeight E|:=abs_sub _ _
      _ ≤ _ :=by rw[abs_of_nonneg hD.1,abs_of_nonneg (mul_nonneg hk.le hr.1)];exact add_le_add hD.2 (mul_le_of_le_one_right hk.le hr.2)
  have hfar:IntegrableOn (logRemainder f c q) (Ioi T):=by
    let A:=2*k*(q+(f/c)^2)
    have hpow:IntegrableOn (fun E:ℝ=>E^(-(3:ℝ))) (Ioi T):=integrableOn_Ioi_rpow_of_lt (by norm_num) hT
    apply ((hpow.const_mul A).add ((integrableOn_exp_neg_Ioi T).const_mul k)).mono' (rem_meas _ _ _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
    have hz:=hT.trans hE;have h1:1≤E:=(le_max_left _ _).trans hE.le
    have hl:=large_bound hf hc hq ((le_max_right _ _).trans_lt hE)
    have H:logRemainder f c q E=(energyCut (1/2) f c q E-k/E)+k*exp (-E)/E:=by unfold logRemainder refWeight k;ring
    change |logRemainder f c q E|≤A*E^(-(3:ℝ))+k*exp (-E)
    rw[H,rpow_neg hz.le,rpow_ofNat,←div_eq_mul_inv];apply (abs_add_le ..).trans
    apply add_le_add hl
    rw[abs_of_nonneg (div_nonneg (mul_nonneg hk.le (exp_pos _).le) hz.le)]
    exact div_le_self (mul_nonneg hk.le (exp_pos _).le) h1
  rw[←Ioc_union_Ioi_eq_Ioi hT.le,integrableOn_union];exact ⟨hnear,hfar⟩

private theorem frullani_ref {ε:ℝ}(he:0<ε):
    IntegrableOn (fun E=>refWeight E*exp (-ε*E)) (Ioi 0) ∧
    (∫E in Ioi (0:ℝ),refWeight E*exp (-ε*E))=log ((1+ε)/ε) := by
  let F:=fun E:ℝ=>exp (-E)
  have hI:IntegrableOn (fun E=>refWeight E*exp (-ε*E)) (Ioi 0):=by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr he) 0).mono' (ref_meas.mul (by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
    change ‖refWeight E*exp (-ε*E)‖≤exp (-ε*E)
    rw[Real.norm_of_nonneg (mul_nonneg (ref_bounds hE).1 (exp_pos _).le)];exact mul_le_of_le_one_left (exp_pos _).le (ref_bounds hE).2
  have hel(E:ℝ):E⁻¹ • (F (ε*E)-F ((1+ε)*E))=refWeight E*exp (-ε*E):=by
    unfold F refWeight;rw[smul_eq_mul,show -((1+ε)*E)=(-E)+(-ε*E) by ring,exp_add,neg_mul];ring
  have cont:Continuous F:=by unfold F;fun_prop
  have hL:Tendsto F (𝓝[>]0) (𝓝 1):=by simpa only[F,neg_zero,exp_zero] using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR:Tendsto F atTop (𝓝 0):=tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have HF:=Frullani.integral_Ioi_eq (cont.locallyIntegrable.locallyIntegrableOn (Ioi 0)) he (by linarith :0<1+ε) hL hR (hI.congr_fun (fun x _=>(hel x).symm) measurableSet_Ioi)
  simp_rw[hel] at HF;exact ⟨hI,by simpa only[smul_eq_mul,sub_zero,mul_one] using HF⟩

/-- Finite part after subtracting the exact log. The reference unit is
one in angular-energy units; the statement records the convergent
remainder and can therefore be compared across subtraction schemes. -/
theorem dimensionOne_log_finite_part {f c q:ℝ}(hf:0<f)(hc:0<c)(hq:0≤q):
    Tendsto (fun ε=>timeKernel (1/2) f c q ε+logCoefficient c*log ε) (𝓝[>]0)
      (𝓝 (∫E in Ioi (0:ℝ),logRemainder f c q E)) := by
  let R:=logRemainder f c q;let k:=logCoefficient c
  have hI:=finite_log_remainder hf hc hq
  have Hd:Tendsto (fun ε=>∫E in Ioi (0:ℝ),R E*exp (-ε*E)) (𝓝[>]0) (𝓝 (∫E in Ioi (0:ℝ),R E)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun E=>‖R E‖)
    · exact Eventually.of_forall fun ε=>((rem_meas f c q).mul (by fun_prop : Measurable (fun E:ℝ=>exp (-ε*E)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
      rw[norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hE.le))
    · exact hI.norm
    · apply Eventually.of_forall;intro E
      have hh:Continuous (fun ε:ℝ=>R E*exp (-ε*E)):=by fun_prop
      simpa only[neg_zero,zero_mul,exp_zero,mul_one] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have Hlog:Tendsto (fun ε:ℝ=>k*log (1+ε)) (𝓝[>]0) (𝓝 0):=by
    have hC:ContinuousAt (fun ε:ℝ=>k*log (1+ε)) 0:=by fun_prop (disch:=norm_num)
    simpa only[add_zero,log_one,mul_zero] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have H:=Hd.add Hlog;rw[add_zero] at H;apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0<ε at he
  have hR:IntegrableOn (fun E=>R E*exp (-ε*E)) (Ioi 0):=by
    apply hI.norm.mono' ((rem_meas _ _ _).mul (by fun_prop : Measurable (fun E:ℝ=>exp (-ε*E)))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with E hE
    change ‖R E*exp (-ε*E)‖≤‖R E‖
    rw[norm_mul,Real.norm_of_nonneg (exp_pos _).le];exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) hE.le))
  have href:=frullani_ref he
  have hT:timeKernel (1/2) f c q ε=(∫E in Ioi (0:ℝ),R E*exp (-ε*E))+k*log ((1+ε)/ε):=by
    rw[←zerothMoment_eq_timeKernel (by norm_num) (by norm_num) hf hc hq he,←href.2,←integral_const_mul,←integral_add hR (href.1.const_mul k)]
    apply setIntegral_congr_fun measurableSet_Ioi;intro E _
    change E^(0:ℝ)*energyCut (1/2) f c q E*exp (-ε*E)=(energyCut (1/2) f c q E-k*refWeight E)*exp (-ε*E)+k*(refWeight E*exp (-ε*E));rw[rpow_zero,one_mul];ring
  rw[hT,log_div (by linarith :1+ε≠0) he.ne'];ring

#print axioms dimensionOne_log_finite_part
end
end AdS4CFT3.Scalar.RobinSpectral
