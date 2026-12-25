import AdS4CFT3.ThermalEuler
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Both thermal boundary data of the *same* convergent ingoing complex
Euler integral. The subleading flux is computed by rescaling w=u t before
taking the limit; it is not inferred from a hypergeometric connection table. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem boundaryIntegrand (a b:ℂ)(s:ℝ)(w:ℝ):
    thermalJet a b s 0 0 w=betaRay (s:ℂ) b w:=by
  unfold thermalJet betaRay;simp only[Nat.cast_zero,add_zero]
  rw[show (s:ℂ)-1=(a+(s:ℂ)-1)+(-a) by ring,posPower_add,add_comm b (s:ℂ)];ring

theorem euler_source {a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s):
    Tendsto (eulerMode a b s) (𝓝[>]0) (𝓝 (Complex.betaIntegral (s:ℂ) b)):=by
  rw[←betaRay_value]
  apply tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (F:=thermalJet a b s 0) (fun w=>‖betaRay (s:ℂ) b w‖)
  · exact Eventually.of_forall fun u=>(show Measurable (thermalJet a b s 0 u) by unfold thermalJet posPower;fun_prop).aestronglyMeasurable
  · filter_upwards[self_mem_nhdsWithin] with u hu;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
    exact jet_zero_bound ha b s (show 0<u from hu).le hw
  · exact (betaRay_integrable (A:=(s:ℂ)) hs hb).norm
  · filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
    rw[←boundaryIntegrand a b s w];apply ContinuousAt.continuousWithinAt
    unfold thermalJet;apply continuousAt_const.mul
    exact ((posPower_deriv _ (by simpa using (show 0<w from hw) : 0<w+0)).continuousAt.comp (continuousAt_const.add continuousAt_id))

theorem euler_horizon (a b:ℂ)(s:ℝ):eulerMode a b s 1=Complex.betaIntegral (a+(s:ℂ)) b:=by
  rw[←betaRay_value];unfold eulerMode moment;apply setIntegral_congr_fun measurableSet_Ioi;intro w _
  unfold thermalJet betaRay;simp only[Nat.cast_zero,add_zero];rw[add_comm w 1,mul_assoc,←posPower_add];congr 3;ring

private def fluxRay (a b:ℂ)(s u w:ℝ):ℂ:=betaRay (a+(s:ℂ)) (1-(s:ℂ)) w*posPower (-(b+(s:ℂ))) (1+u*w)

private theorem flux_integrand (a b:ℂ)(s:ℝ){u w:ℝ}(hu:0<u)(hw:0<w):
    ((u^(1-s):ℝ):ℂ)*(u:ℂ)*thermalJet a b s 1 u (u*w)=fluxRay a b s u w:=by
  have T:0<1+w:=by positivity
  unfold thermalJet fluxRay betaRay;simp only[Nat.cast_one]
  rw[show u*w+u=u*(1+w) by ring,posPower_mul _ hu hw,posPower_mul _ hu T,show a+(s:ℂ)+(1-(s:ℂ))=a+1 by ring]
  have K:((u^(1-s):ℝ):ℂ)*(u:ℂ)*posPower (a+(s:ℂ)-1) u*posPower (-(a+1)) u=1:=by
    rw[←posPower_real (1-s) hu,←posPower_one hu,←posPower_add,←posPower_add,←posPower_add,show (((1-s:ℝ):ℂ)+1+(a+(s:ℂ)-1)+-(a+1))=0 by push_cast;ring,posPower_0]
  calc
    _=(((u^(1-s):ℝ):ℂ)*(u:ℂ)*posPower (a+(s:ℂ)-1) u*posPower (-(a+1)) u)*(posPower (a+(s:ℂ)-1) w*posPower (-(a+1)) (1+w)*posPower (-(b+(s:ℂ))) (1+u*w)):=by ring
    _=_:=by rw[K,one_mul]

theorem euler_flux_rescale (a b:ℂ)(s:ℝ){u:ℝ}(hu:0<u):
    ((u^(1-s):ℝ):ℂ)*moment a b s 1 u=∫w in Ioi (0:ℝ),fluxRay a b s u w:=by
  have J:=integral_comp_mul_left_Ioi' (thermalJet a b s 1 u) (0:ℝ) hu
  rw[mul_zero,Complex.real_smul] at J
  unfold moment;rw[←J,←mul_assoc,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro w hw;exact flux_integrand a b s hu hw

theorem euler_flux {a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hS:s<1):
    Tendsto (fun u:ℝ=>((u^(1-s):ℝ):ℂ)*deriv (eulerMode a b s) u) (𝓝[>]0)
      (𝓝 ((-a)*Complex.betaIntegral (a+(s:ℂ)) (1-(s:ℂ)))):=by
  have P:0<(a+(s:ℂ)).re:=by simp;linarith
  have Q:0<(1-(s:ℂ)).re:=by simpa using sub_pos.mpr hS
  have Z:Tendsto (fun u:ℝ=>∫w in Ioi (0:ℝ),fluxRay a b s u w) (𝓝[>]0) (𝓝 (Complex.betaIntegral (a+(s:ℂ)) (1-(s:ℂ)))):=by
    rw[←betaRay_value];apply tendsto_integral_filter_of_dominated_convergence (F:=fluxRay a b s) (fun w=>‖betaRay (a+(s:ℂ)) (1-(s:ℂ)) w‖)
    · exact Eventually.of_forall fun u=>(show Measurable (fluxRay a b s u) by unfold fluxRay betaRay posPower;fun_prop).aestronglyMeasurable
    · filter_upwards[self_mem_nhdsWithin] with u hu;filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
      have U:0<u:=hu;have W:0<w:=hw
      unfold fluxRay;rw[norm_mul];apply mul_le_of_le_one_right (norm_nonneg _)
      rw[posPower_norm _ (by positivity)];apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith[mul_pos U W])
      simp;linarith
    · exact (betaRay_integrable P Q).norm
    · filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw
      have C:ContinuousAt (fluxRay a b s · w) 0:=by
        unfold fluxRay;apply continuousAt_const.mul
        apply ContinuousAt.comp_of_eq (f:=fun u:ℝ=>1+u*w) (g:=posPower (-(b+(s:ℂ)))) (posPower_deriv _ zero_lt_one).continuousAt (by fun_prop);ring
      simpa only[fluxRay,zero_mul,add_zero,posPower_at_one,mul_one] using C.continuousWithinAt.tendsto (s:=Ioi 0)
  apply (Z.const_mul (-a)).congr';filter_upwards[self_mem_nhdsWithin] with u hu
  have U:0<u:=hu;rw[(euler_jets ha hb hs U).1.deriv,←euler_flux_rescale a b s U];ring

#print axioms euler_source
#print axioms euler_flux
end
end AdS4CFT3.Scalar.Thermal
