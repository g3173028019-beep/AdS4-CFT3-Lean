import AdS4CFT3.ScalarRobinDispersion

/-! The exact zero-momentum sum rule for the mixed 2-point spectral density.
There is continuum all the way to zero mass but no zero-momentum divergence. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem density_measurable (s f c:ℝ):Measurable (density s f c) := by
  unfold density cutReal cutImag;fun_prop

theorem threshold_sum_rule {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c):
    IntegrableOn (fun t=>density s f c t/t) (Ioi (0:ℝ)) ∧ (∫t in Ioi (0:ℝ),density s f c t/t)=1/f := by
  let μ:=volume.restrict (Ioi (0:ℝ));let D:=density s f c
  let x:=fun n:ℕ=>1/((n:ℝ)+1)
  let G:=fun (n:ℕ)(t:ℝ)=>D t/(x n+t)
  have hx(n:ℕ):0<x n:=by unfold x;positivity
  have hx0:Tendsto x atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hp:∀ᵐ t ∂μ,0<t:=ae_restrict_mem (μ:=volume) measurableSet_Ioi
  have hGn(n:ℕ):0≤ᵐ[μ] G n:=by filter_upwards [hp] with t ht';exact (div_pos (density_pos hs ht hc ht' f) (add_pos (hx n) ht')).le
  have hZ:0≤ᵐ[μ] fun t=>D t/t:=by filter_upwards [hp] with t ht';exact (div_pos (density_pos hs ht hc ht' f) ht').le
  have hI(n:ℕ):Integrable (G n) μ :=(Stieltjes_representation hs ht hf hc (hx n)).1
  have H:Tendsto (fun n:ℕ=>∫⁻t,ENNReal.ofReal (G n t) ∂μ) atTop (𝓝 (∫⁻t,ENNReal.ofReal (D t/t) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n=>(hI n).aemeasurable.ennreal_ofReal
    · filter_upwards [hp] with t ht';intro n m hm;apply ENNReal.ofReal_le_ofReal
      have hmn:x m≤x n:=by unfold x;gcongr
      exact div_le_div_of_nonneg_left (density_pos hs ht hc ht' f).le (add_pos (hx m) ht') (add_le_add hmn (le_refl t))
    · filter_upwards [hp] with t ht'
      have hden:Tendsto (fun n=>x n+t) atTop (𝓝 t):=by simpa only[zero_add] using hx0.add_const t
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div hden ht'.ne')
  have hN(n:ℕ):(∫⁻t,ENNReal.ofReal (G n t) ∂μ)=ENNReal.ofReal (1/(f+c*(x n)^s)):=by
    rw[←ofReal_integral_eq_lintegral_ofReal (hI n) (hGn n)];exact congrArg ENNReal.ofReal (Stieltjes_representation hs ht hf hc (hx n)).2
  have he:Tendsto (fun n=> (x n)^s) atTop (𝓝 0):=by
    simpa only[Function.comp_def,zero_rpow hs.ne'] using ((continuous_rpow_const hs.le).tendsto 0).comp hx0
  have hh:Tendsto (fun n=>1/(f+c*(x n)^s)) atTop (𝓝 (1/f)):=by
    have hden:= (he.const_mul c).const_add f
    simp only[mul_zero,add_zero] at hden
    exact tendsto_const_nhds.div hden hf.ne'
  have heq: (∫⁻t,ENNReal.ofReal (D t/t) ∂μ)=ENNReal.ofReal (1/f):=tendsto_nhds_unique H (((ENNReal.continuous_ofReal.tendsto _).comp hh).congr (fun n=>(hN n).symm))
  have hI0:Integrable (fun t=>D t/t) μ:=⟨((density_measurable s f c).div measurable_id).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hZ).2 (heq.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI0,?_⟩;apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hZ) (one_div_nonneg.mpr hf.le)).mp
  exact (ofReal_integral_eq_lintegral_ofReal hI0 hZ).trans heq

theorem Stieltjes_nonneg {s f c x:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(hx:0≤x):
    IntegrableOn (fun t:ℝ=>density s f c t/(x+t)) (Ioi 0) ∧
    (∫t in Ioi (0:ℝ),density s f c t/(x+t))=1/(f+c*x^s) := by
  rcases eq_or_lt_of_le hx with he|hx'
  · subst x;simpa only[zero_add,zero_rpow hs.ne',mul_zero,add_zero] using threshold_sum_rule hs ht hf hc
  · exact Stieltjes_representation hs ht hf hc hx'

#print axioms threshold_sum_rule
end
end AdS4CFT3.Scalar.RobinSpectral
