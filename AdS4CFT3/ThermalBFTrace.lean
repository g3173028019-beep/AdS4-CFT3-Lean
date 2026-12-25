import AdS4CFT3.ThermalBFEquation
import AdS4CFT3.ThermalBFLogarithm
import AdS4CFT3.ThermalBFDigamma

/-! Independent radial derivation of the true logarithmic source and
finite response at the BF mass. Units: z=1/r=√u. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma beta_one_eval {a:ℂ}(A:0<a.re):Complex.betaIntegral a 1=1/a:=by
  have N:=re_pos_ne A;rw[Complex.betaIntegral_eq_Gamma_mul_div _ _ A (by norm_num),Complex.Gamma_one,mul_one,Complex.Gamma_add_one _ N];field_simp [N,Complex.Gamma_ne_zero_of_re_pos A]
lemma bfEuler_flux {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun u:ℝ=>(u:ℂ)*deriv (eulerMode a b 0) u) (𝓝[>]0) (𝓝 (-1)):=by
  let F:=fun u w:ℝ=>betaRay a 1 w*posPower (-b) (1+u*w)
  have Z:Tendsto (fun u:ℝ=>∫w in Ioi (0:ℝ),F u w) (𝓝[>]0) (𝓝 (Complex.betaIntegral a 1)):=by
    rw[←betaRay_value];apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun w=>‖betaRay a 1 w‖)
    · exact Eventually.of_forall fun u=>(show Measurable (F u) by unfold F betaRay posPower;fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u U;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w W
      have V:0<u*w:=mul_pos U W;unfold F;rw[norm_mul,posPower_norm _ (by linarith:0<1+u*w),Complex.neg_re]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    · exact (betaRay_integrable A (by norm_num)).norm
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w _
      have C:ContinuousAt (F · w) 0:=by
        apply continuousAt_const.mul;apply ContinuousAt.comp_of_eq (f:=fun u:ℝ=>1+u*w) (g:=posPower (-b)) (posPower_deriv _ zero_lt_one).continuousAt (by fun_prop);ring
      simpa only[F,zero_mul,add_zero,posPower_at_one,mul_one] using C.continuousWithinAt.tendsto (s:=Ioi 0)
  have Y:=Z.const_mul (-a);rw[beta_one_eval A,show -a*(1/a)= -1 by field_simp [re_pos_ne A]] at Y
  apply Y.congr';filter_upwards [self_mem_nhdsWithin] with u U;have P:0<u:=U
  have H:=euler_flux_rescale a b 0 P
  change ((u^(1-(0:ℝ)):ℝ):ℂ)*moment a b 0 1 u=∫w in Ioi (0:ℝ),betaRay (a+((0:ℝ):ℂ)) (1-((0:ℝ):ℂ)) w*posPower (-(b+((0:ℝ):ℂ))) (1+u*w) at H
  simp only[sub_zero,Complex.ofReal_zero,add_zero,Real.rpow_one] at H
  rw[(bfEuler_jets A B P).1.deriv];change -a*(∫w in Ioi (0:ℝ),betaRay a 1 w*posPower (-b) (1+u*w))=_
  rw[←H];ring

lemma bfEuler_true_trace {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun u:ℝ=>eulerMode a b 0 u+(Real.log u:ℂ)) (𝓝[>]0) (𝓝 (2*bfDatum a b)):=by
  have H:=endpoint_finite_part A B;rw[bfConstant_eq_digamma A,bfConstant_eq_digamma B] at H
  rw[show 2*bfDatum a b=(Complex.digamma 1-Complex.digamma a)+(Complex.digamma 1-Complex.digamma b) by unfold bfDatum;ring];exact H
lemma bfHorizonWeight {p:ℂ}:HasDerivAt (fun u:ℝ=>posPower p (1-u)) (-p) 0:=by
  have H:= (posPower_deriv p zero_lt_one).scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub 1) (sub_zero 1).symm
  simpa only[Function.comp_def,posPower_at_one,mul_one,Complex.ofReal_one,div_one,Complex.real_smul,Complex.ofReal_neg,neg_mul,one_mul] using H
lemma radialPref_log (p:ℂ):
    Tendsto (fun u:ℝ=>(1-posPower p (1-u))*(Real.log u:ℂ)) (𝓝[>]0) (𝓝 0):=by
  let h:=fun u:ℝ=>1-posPower p (1-u)
  have D:HasDerivAt h p 0:=by simpa only[neg_neg] using (bfHorizonWeight (p:=p)).const_sub 1
  have Q:=(hasDerivAt_iff_tendsto_slope_left_right.mp D).2
  have P:Tendsto (fun u:ℝ=>((u*Real.log u:ℝ):ℂ)) (𝓝[>]0) (𝓝 0):=by
    simpa only[Function.comp_def,zero_mul,Complex.ofReal_zero] using (Complex.continuous_ofReal.comp Real.continuous_mul_log).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
  have T:=Q.mul P;rw[mul_zero] at T;apply T.congr';filter_upwards [self_mem_nhdsWithin] with u U;have N:0<u:=U
  change _root_.slope h 0 u*(((u*Real.log u):ℝ):ℂ)=_
  rw[_root_.slope,sub_zero,vsub_eq_sub,show h 0=0 by simp [h],sub_zero,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul];unfold h;field_simp [Complex.ofReal_ne_zero.mpr N.ne']
theorem bfStripped_true_trace {a b:ℂ}(A:0<a.re)(B:0<b.re)(p:ℂ):
    Tendsto (fun u:ℝ=>stripped p a b 0 u+(Real.log u:ℂ)) (𝓝[>]0) (𝓝 (2*bfDatum a b)):=by
  have H:Tendsto (fun u:ℝ=>posPower p (1-u)) (𝓝[>]0) (𝓝 1):=by
    simpa only[sub_zero,posPower_at_one] using (bfHorizonWeight (p:=p)).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have T:= (H.mul (bfEuler_true_trace A B)).add (radialPref_log p);rw[one_mul,add_zero] at T
  apply T.congr;intro u;unfold stripped;ring
#print axioms bfStripped_true_trace
#print axioms bfEuler_flux
end
end AdS4CFT3.Scalar.Thermal
