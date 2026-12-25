import AdS4CFT3.ThermalBoundary
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Interior KG/Gauss equation for the very integral whose two boundary
limits were computed. The transformed integrand is a certified total derivative;
both ends of the noncompact integration ray are controlled for complex parameters. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def certificate (a b:ℂ)(s u w:ℝ):ℂ:=a*(w:ℂ)*(1+w)/(w+u)*thermalJet a b s 0 u w
private def resIntegrand (a b:ℂ)(s u w:ℝ):ℂ:=
  ((u:ℂ)*(1-u)*a*(a+1))*thermalJet a b s 2 u w-
  ((1-(s:ℂ)-(a+b+1)*u)*a)*thermalJet a b s 1 u w-(a*b)*thermalJet a b s 0 u w

private theorem pow_up (p:ℂ){x:ℝ}(hx:0<x):posPower (p+1) x=posPower p x*(x:ℂ):=by rw[posPower_add,posPower_one hx]
private theorem pow_dn (p:ℂ){x:ℝ}(hx:0<x):posPower (p-1) x=posPower p x/(x:ℂ):=by rw[sub_eq_add_neg,posPower_add,posPower_neg,posPower_one hx];ring

private theorem cer_compact (a b:ℂ)(s:ℝ){u w:ℝ}(hu:0<u)(hw:0<w):
    certificate a b s u w=a*posPower (a+(s:ℂ)) w*posPower (1-(b+(s:ℂ))) (1+w)*posPower (-(a+1)) (w+u):=by
  have T:0<1+w:=by positivity
  have V:0<w+u:=by positivity
  rw[certificate,thermalJet,pow_dn _ hw,show 1-(b+(s:ℂ))= -(b+(s:ℂ))+1 by ring,pow_up _ T,show -(a+1)= -a-1 by ring,pow_dn _ V]
  simp only[Nat.cast_zero,add_zero];push_cast;field_simp[Complex.ofReal_ne_zero.mpr hw.ne'] <;> ring

private theorem cer_large (a b:ℂ)(s:ℝ){u w:ℝ}(hu:0<u)(hw:0<w):
    certificate a b s u w=a*posPower (-b) w*posPower (1-(b+(s:ℂ))) (1+1/w)*posPower (-(a+1)) (1+u/w):=by
  have T:0<1+1/w:=by positivity
  have V:0<1+u/w:=by positivity
  rw[cer_compact a b s hu hw,show 1+w=w*(1+1/w) by field_simp[hw.ne'] <;> ring,show w+u=w*(1+u/w) by field_simp[hw.ne'] <;> ring,posPower_mul _ hw T,posPower_mul _ hw V]
  have F:posPower (-b) w=posPower (a+(s:ℂ)) w*posPower (1-(b+(s:ℂ))) w*posPower (-(a+1)) w:=by
    rw[←posPower_add,←posPower_add];congr 1;ring
  rw[F];ring

private theorem limit_pow_zero {p:ℂ}(h:0<p.re):Tendsto (posPower p) (𝓝[>]0) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:ContinuousAt (fun x:ℝ=>x^p.re) 0:=(Real.continuous_rpow_const h.le).continuousAt
  apply (show Tendsto _ (𝓝[>](0:ℝ)) (𝓝 (0:ℝ)) by simpa only[Real.zero_rpow h.ne'] using H.continuousWithinAt.tendsto (s:=Ioi 0)).congr'
  filter_upwards[self_mem_nhdsWithin] with x hx using (posPower_norm p hx).symm
private theorem limit_pow_inf {p:ℂ}(h:0<p.re):Tendsto (posPower (-p)) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr;apply (tendsto_rpow_neg_atTop h).congr'
  filter_upwards[eventually_gt_atTop (0:ℝ)] with x hx;rw[posPower_norm _ hx,Complex.neg_re]

set_option maxHeartbeats 700000 in
private theorem cer_ends {a b:ℂ}{s u:ℝ}(A:0<(a+(s:ℂ)).re)(hb:0<b.re)(hu:0<u):
    ContinuousWithinAt (certificate a b s u) (Ici 0) 0 ∧ Tendsto (certificate a b s u) atTop (𝓝 0):=by
  let q:ℂ:=1-(b+(s:ℂ));let p:ℂ:= -(a+1)
  have C:ContinuousAt (fun w:ℝ=>posPower q (1+w)) 0:=((posPower_deriv q (show 0<(1:ℝ)+0 by norm_num)).continuousAt.comp (show ContinuousAt (fun w:ℝ=>1+w) 0 by fun_prop))
  have D:ContinuousAt (fun w:ℝ=>posPower p (w+u)) 0:=by
    apply ContinuousAt.comp_of_eq (f:=fun w:ℝ=>w+u) (g:=posPower p) (posPower_deriv p hu).continuousAt (by fun_prop);simp
  have I:Tendsto (fun w:ℝ=>1/w) atTop (𝓝 0):=by simpa only[one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have J:Tendsto (fun w:ℝ=>u/w) atTop (𝓝 0):=by simpa only[div_eq_mul_inv,mul_zero,one_mul] using I.const_mul u
  have T:Tendsto (fun w:ℝ=>1+1/w) atTop (𝓝 1):=by simpa only[add_zero] using I.const_add 1
  have U:Tendsto (fun w:ℝ=>1+u/w) atTop (𝓝 1):=by simpa only[add_zero] using J.const_add 1
  constructor
  · apply continuousWithinAt_Ioi_iff_Ici.mp;change Tendsto _ _ (𝓝 (certificate a b s u 0))
    have E:=(((limit_pow_zero A).const_mul a).mul (C.continuousWithinAt.tendsto (s:=Ioi 0))).mul (D.continuousWithinAt.tendsto (s:=Ioi 0))
    rw[show certificate a b s u 0=0 by simp[certificate]]
    apply (show Tendsto _ (𝓝[>](0:ℝ)) (𝓝 (0:ℂ)) by simpa only[mul_zero,zero_mul] using E).congr'
    filter_upwards[self_mem_nhdsWithin] with w hw using (cer_compact a b s hu hw).symm
  · have E:=(((limit_pow_inf hb).const_mul a).mul ((posPower_deriv q zero_lt_one).continuousAt.tendsto.comp T)).mul ((posPower_deriv p zero_lt_one).continuousAt.tendsto.comp U)
    apply (show Tendsto _ atTop (𝓝 (0:ℂ)) by simpa only[mul_zero,zero_mul] using E).congr'
    filter_upwards[eventually_gt_atTop (0:ℝ)] with w hw using (cer_large a b s hu hw).symm

private theorem rational_step (a b s u w:ℂ)(W:w≠0)(T:1+w≠0)(V:w+u≠0):
    ((a+s)/w+(1-(b+s))/(1+w)+(-(a+1))/(w+u))*(a*w*(1+w)/(w+u))=
    u*(1-u)*a*(a+1)/(w+u)^2-(1-s-(a+b+1)*u)*a/(w+u)-a*b:=by
  field_simp[W,T,V] <;> ring

private theorem cer_deriv (a b:ℂ)(s:ℝ){u w:ℝ}(hu:0<u)(hw:0<w):
    HasDerivAt (certificate a b s u) (resIntegrand a b s u w) w:=by
  let A:=a+(s:ℂ);let B:=1-(b+(s:ℂ));let C:= -(a+1)
  have T:0<1+w:=by positivity
  have V:0<w+u:=by positivity
  have wc:(w:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hw.ne'
  have tc:1+(w:ℂ)≠0:=by exact_mod_cast T.ne'
  have vc:(w:ℂ)+u≠0:=by exact_mod_cast V.ne'
  have E:certificate a b s u =ᶠ[𝓝 w] fun t=>a*posPower A t*posPower B (1+t)*posPower C (t+u):=(show ∀ᶠ t in 𝓝 w,0<t from Ioi_mem_nhds hw).mono fun _ h=>cer_compact a b s hu h
  have D1:=posPower_deriv A hw
  have D2:HasDerivAt (fun t:ℝ=>posPower B (1+t)) (B*posPower B (1+w)/((1+w:ℝ):ℂ)) w:=by convert (posPower_deriv B T).scomp w ((hasDerivAt_id w).const_add 1) using 1 <;> first | rfl | simp
  have D3:HasDerivAt (fun t:ℝ=>posPower C (t+u)) (C*posPower C (w+u)/((w+u:ℝ):ℂ)) w:=by convert (posPower_deriv C V).scomp w ((hasDerivAt_id w).add_const u) using 1 <;> first | rfl | simp
  have J:=((((D1.const_mul a).fun_mul D2).fun_mul D3).congr_of_eventuallyEq E)
  apply J.congr_deriv
  have eq:=cer_compact a b s hu hw
  have Y:=rational_step a b s u w wc tc vc
  change _=resIntegrand a b s u w
  calc
    _=(A/(w:ℂ)+B/(1+(w:ℂ))+C/((w:ℂ)+u))*(a*posPower A w*posPower B (1+w)*posPower C (w+u)):=by push_cast;ring
    _=(A/(w:ℂ)+B/(1+(w:ℂ))+C/((w:ℂ)+u))*(a*(w:ℂ)*(1+w)/(w+u))*thermalJet a b s 0 u w:=by rw[←eq,certificate];ring
    _=_:=by rw[Y];unfold resIntegrand;rw[jet_shift a b s 2 V,jet_shift a b s 1 V];push_cast;ring

/-- Actual Gauss equation for the Euler-smeared field. No coefficient from
the boundary limit or a QFT correlator enters this interior proof. -/
theorem euler_gauss_from_jets {a b:ℂ}{s u:ℝ}(ha:0<(a+(s:ℂ)).re)(hb:0<b.re)(hu:0<u)
    (I:∀j:ℕ,IntegrableOn (thermalJet a b s j u) (Ioi 0))
    (e1:HasDerivAt (eulerMode a b s) (-a*moment a b s 1 u) u)
    (e2:HasDerivAt (deriv (eulerMode a b s)) (a*(a+1)*moment a b s 2 u) u):
    forwardGauss a b (1-(s:ℂ)) (eulerMode a b s) u=0:=by
  have ends:=cer_ends ha hb hu
  have rI:IntegrableOn (resIntegrand a b s u) (Ioi 0):=(((I 2).const_mul _).sub ((I 1).const_mul _)).sub ((I 0).const_mul _)
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto ends.1 (fun w hw=>cer_deriv a b s hu hw) rI ends.2
  have E:(∫w in Ioi (0:ℝ),resIntegrand a b s u w)=0:=by simpa[certificate] using H
  have J: (∫w in Ioi (0:ℝ),resIntegrand a b s u w)=((u:ℂ)*(1-u)*a*(a+1))*moment a b s 2 u-((1-(s:ℂ)-(a+b+1)*u)*a)*moment a b s 1 u-(a*b)*moment a b s 0 u:=by
    unfold resIntegrand moment
    have A:=integral_sub (((I 2).const_mul ((u:ℂ)*(1-u)*a*(a+1))).sub ((I 1).const_mul ((1-(s:ℂ)-(a+b+1)*u)*a))) ((I 0).const_mul (a*b))
    simp only[Pi.sub_apply] at A;rw[A,integral_sub ((I 2).const_mul _) ((I 1).const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  rw[J] at E
  rw[forwardGauss,e1.deriv,e2.deriv];unfold eulerMode;linear_combination E

/-- Open BF-window specialization of the common integration certificate. -/
theorem euler_gauss {a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:0<u):
    forwardGauss a b (1-(s:ℂ)) (eulerMode a b s) u=0:=
  euler_gauss_from_jets (by simp;linarith) hb hu (thermalJet_integrable ha hb hs hu) (euler_jets ha hb hs hu).1 (euler_jets ha hb hs hu).2

#print axioms euler_gauss
end
end AdS4CFT3.Scalar.Thermal
