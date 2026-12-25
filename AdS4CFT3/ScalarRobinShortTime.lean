import AdS4CFT3.ScalarRobinContact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Abelian ultraviolet asymptotics for the actual mixed spectral measure.
All real energy moments above threshold are controlled with an explicit
Gamma coefficient by one rescaling and one justified dominated limit. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

def energyCut (s f c q E:ℝ):ℝ:=(Ioi (√q)).indicator (energyWeight s f c q) E
def energyShape (s f c q E:ℝ):ℝ:=E^(2*s)*energyCut s f c q E
def laplaceMoment (s f c q m ε:ℝ):ℝ:=∫E in Ioi (0:ℝ),E^m*energyCut s f c q E*exp (-ε*E)

theorem energyCut_meas (s f c q:ℝ):Measurable (energyCut s f c q):=by
  apply Measurable.indicator _ measurableSet_Ioi
  exact (density_measurable s f c).comp (show Measurable (fun E:ℝ=>E^2-q) by fun_prop)
private theorem shape_meas (s f c q:ℝ):Measurable (energyShape s f c q):=
  (show Measurable (fun E:ℝ=>E^(2*s)) by fun_prop).mul (energyCut_meas _ _ _ _)

theorem shape_tail {s c:ℝ}(hs:0<s)(ht:s<1)(hc:0<c)(f q:ℝ):
    Tendsto (energyShape s f c q) atTop (𝓝 (highEnergy s c)):=by
  apply (spectrum_tail hs ht hc f q).congr'
  filter_upwards [eventually_gt_atTop (√q)] with E hE;simp only[energyShape,energyCut,indicator_of_mem (show E∈Ioi (√q) from hE)]

theorem shape_bound {s f c q:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q):
    ∃M:ℝ,0≤M ∧ ∀E:ℝ,0≤energyShape s f c q E ∧ energyShape s f c q E≤M := by
  have HK:=highEnergy_pos hs ht hc
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((tendsto_order.1 (shape_tail hs ht hc f q)).2 (2*highEnergy s c) (by linarith))
  let R:=max 1 N;let M:=max (2*highEnergy s c) (R^(2*s)*peak s f)
  have hm:0≤M:=(by positivity : 0≤2*highEnergy s c).trans (le_max_left _ _)
  refine ⟨M,hm,?_⟩;intro E
  by_cases hE:√q<E
  · have hE0:0<E:=(sqrt_nonneg q).trans_lt hE
    have hm':0<E^2-q:=by
      have h: (√q)^2<E^2:=(sq_lt_sq₀ (sqrt_nonneg _) hE0.le).mpr hE
      rwa[sq_sqrt hq,←sub_pos] at h
    have hr:=density_pos hs ht hc hm' f
    have he:energyShape s f c q E=E^(2*s)*density s f c (E^2-q):=by simp only[energyShape,energyCut,energyWeight,indicator_of_mem (show E∈Ioi (√q) from hE)]
    refine ⟨he.symm ▸ mul_nonneg (rpow_nonneg hE0.le _) hr.le,?_⟩
    by_cases hx:N≤E
    · exact (hN E hx).le.trans (le_max_left _ _)
    · rw[he];apply le_trans _ (le_max_right _ _)
      exact mul_le_mul (rpow_le_rpow hE0.le ((le_of_not_ge hx).trans (le_max_right _ _)) (by positivity)) (density_le_peak hs ht hf hc hm') hr.le (rpow_nonneg (by unfold R;positivity) _)
  · simp only[energyShape,energyCut,indicator_of_notMem (show E∉Ioi (√q) from hE),mul_zero];exact ⟨le_refl _,hm⟩

private theorem rescaled_moment (s f c q m:ℝ){ε:ℝ}(he:0<ε):
    ε^(m+1-2*s)*laplaceMoment s f c q m ε=
      ∫y in Ioi (0:ℝ),exp (-y)*y^(m-2*s)*energyShape s f c q (ε⁻¹*y):=by
  let F:=fun y:ℝ=>exp (-y)*y^(m-2*s)*energyShape s f c q (ε⁻¹*y)
  have hc:=integral_comp_mul_left_Ioi' F 0 he
  rw[mul_zero,smul_eq_mul] at hc
  apply Eq.trans _ hc;rw[laplaceMoment,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
  have hε:ε^(m+1-2*s)=ε*ε^(m-2*s):=by rw[show m+1-2*s=1+(m-2*s) by ring,rpow_add he,rpow_one]
  have hx':x^(m-2*s)*x^(2*s)=x^m:=by rw[←rpow_add hx,sub_add_cancel]
  change ε^(m+1-2*s)*(x^m*energyCut s f c q x*exp (-ε*x))=ε*(exp (-(ε*x))*(ε*x)^(m-2*s)*energyShape s f c q (ε⁻¹*(ε*x)))
  rw[hε,←hx',mul_rpow he.le hx.le,inv_mul_cancel_left₀ he.ne',energyShape,neg_mul];ring

/-- For every m > 2s−1, the mth angular-energy Laplace moment diverges
with a controlled coefficient. The proof is not merely a comparison or
formal asymptotic series: the rescaled integral converges by domination. -/
theorem laplaceMoment_asymptotic {s f c q m:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(hm:2*s<m+1):
    Tendsto (fun ε=>ε^(m+1-2*s)*laplaceMoment s f c q m ε) (𝓝[>]0)
      (𝓝 (highEnergy s c*Gamma (m+1-2*s))) := by
  obtain ⟨M,hM,hbound⟩:=shape_bound hs ht hf hc hq
  let B:=fun y:ℝ=>exp (-y)*y^(m-2*s)
  let F:=fun ε y:ℝ=>B y*energyShape s f c q (ε⁻¹*y)
  have ha:0<m+1-2*s:=sub_pos.mpr hm
  have hb:IntegrableOn B (Ioi 0):=by simpa only[B,show (m+1-2*s)-1=m-2*s by ring] using Real.GammaIntegral_convergent ha
  have hg:(∫y in Ioi (0:ℝ),B y)=Gamma (m+1-2*s):=by rw[Gamma_eq_integral ha,show (m+1-2*s)-1=m-2*s by ring]
  have H:Tendsto (fun ε=>∫y in Ioi (0:ℝ),F ε y) (𝓝[>]0) (𝓝 (∫y in Ioi (0:ℝ),B y*highEnergy s c)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>B y*M)
    · apply Eventually.of_forall;intro ε
      have hh:=(shape_meas s f c q).comp (show Measurable (fun y:ℝ=>ε⁻¹*y) by fun_prop)
      have hB:Measurable B:=by unfold B;fun_prop
      exact (hB.mul hh).aestronglyMeasurable
    · apply Eventually.of_forall;intro ε;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      have hBp:0≤B y:=mul_nonneg (exp_pos _).le (rpow_nonneg hy.le _)
      rw[Real.norm_of_nonneg (mul_nonneg hBp (hbound _).1)];exact mul_le_mul_of_nonneg_left (hbound _).2 hBp
    · exact hb.mul_const M
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      exact tendsto_const_nhds.mul ((shape_tail hs ht hc f q).comp ((tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).atTop_mul_const hy))
  have ee:(∫y in Ioi (0:ℝ),B y*highEnergy s c)=highEnergy s c*Gamma (m+1-2*s):=by rw[integral_mul_const,hg,mul_comm]
  rw[ee] at H;apply H.congr';filter_upwards [self_mem_nhdsWithin] with ε he
  exact (rescaled_moment s f c q m he).symm

theorem zerothMoment_eq_timeKernel {s f c q ε:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hq:0≤q)(he:0<ε):
    laplaceMoment s f c q 0 ε=timeKernel s f c q ε := by
  rw[(positive_energy_Laplace hs ht hf hc hq he).2]
  let F:=fun E:ℝ=>energyWeight s f c q E*exp (-E*ε)
  have eq:(fun E:ℝ=>E^(0:ℝ)*energyCut s f c q E*exp (-ε*E))=(Ioi (√q)).indicator F:=by
    funext E;by_cases H:E∈Ioi (√q)
    · rw[energyCut,indicator_of_mem H,indicator_of_mem H,rpow_zero,one_mul];unfold F;rw[show -ε*E= -E*ε by ring]
    · simp[energyCut,indicator_of_notMem H]
  rw[laplaceMoment,eq,MeasureTheory.setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (sqrt_nonneg q))];rfl

theorem shortTime_power {s f c q:ℝ}(hs:0<s)(ht:s<1/2)(hf:0<f)(hc:0<c)(hq:0≤q):
    Tendsto (fun ε=>ε^(1-2*s)*timeKernel s f c q ε) (𝓝[>]0) (𝓝 (highEnergy s c*Gamma (1-2*s))) := by
  have h1:s<1:=by linarith
  have H:=laplaceMoment_asymptotic (m:=0) hs h1 hf hc hq (by linarith)
  simp only[zero_add] at H;apply H.congr';filter_upwards [self_mem_nhdsWithin] with ε he;rw[zerothMoment_eq_timeKernel hs h1 hf hc hq he]

#print axioms laplaceMoment_asymptotic
#print axioms shortTime_power
end
end AdS4CFT3.Scalar.RobinSpectral
