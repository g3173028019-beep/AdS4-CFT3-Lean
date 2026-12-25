import AdS4CFT3.HydroChargeChart
import AdS4CFT3.HydroImplicitCoordinate
/-! # A true longitudinal heat/charge diffusion pole of planar RN--AdS4
This branch belongs to the *other* ingoing Einstein--Maxwell channel. The
horizon amplitude and the normal response survive after dividing by x².
The positive-root Darboux direction is not used as a thermal mode. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 635000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge
open Sound Variation
def stiffness(a:ℝ):ℝ:=(dc a+1/(2*DC.b a))/DC.h a
lemma stiffnessP{a:ℝ}(h:0<a)(ha:a<3):0<stiffness a:=by
 unfold stiffness;have b:0<DC.b a:=by unfold DC.b;positivity
 exact div_pos (add_pos (dcp h) (by positivity)) (DC.hp h.le ha)
def vertical{a:ℝ}(h:0<a)(ha:a<3)(w:E):=fderiv ℂ (F h ha) w ((0,1):E)
lemma vzero{a:ℝ}(h:0<a)(ha:a<3):vertical h ha 0= -(stiffness a:ℂ):=by
 let path:=fun n:ℂ=>((0:ℂ),n)
 have pd:HasDerivAt path (0,1) 0:=(hasDerivAt_const 0 (0:ℂ)).prodMk (hasDerivAt_id' _)
 have v:HasDerivAt (fun n=>F h ha (0,n)) (vertical h ha 0) 0:=(fullA h ha).differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=path) 0 pd
 have re:=funext (line_factor h ha)
 rw[re] at v
 have calcD:HasDerivAt (fun n:ℂ=>n*(n-(dc a:ℂ)-1/(2*(DC.b a:ℂ)))/(DC.h a:ℂ)) (-(stiffness a:ℂ)) 0:=by
   apply (((hasDerivAt_id' (0:ℂ)).fun_mul (((hasDerivAt_id' (0:ℂ)).sub_const (dc a:ℂ)).sub_const (1/(2*(DC.b a:ℂ))))).div_const _).congr_deriv
   unfold stiffness;push_cast;ring
 exact v.unique calcD
lemma zeroF{a:ℝ}(h:0<a)(ha:a<3):F h ha 0=0:=by change F h ha (0,0)=0;rw[line_factor];simp
lemma coordinates{a:ℝ}(h:0<a)(ha:a<3):∃r:ℂ→ℂ,AnalyticAt ℂ r 0 ∧ r 0=0 ∧ (∀ᶠx in 𝓝 (0:ℂ),F h ha (x,r x)=0) ∧
 ∀ᶠw in 𝓝 (0:E),F h ha w=0 → r w.1=w.2:=by
 apply IFT.implicit (fullA h ha) _ (zeroF h ha)
 change vertical h ha 0≠0;rw[vzero];exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (stiffnessP h ha).ne')
def corr{a:ℝ}(h:0<a)(ha:a<3):ℂ→ℂ:=Classical.choose (coordinates h ha)
lemma cs{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (corr h ha) 0 ∧ corr h ha 0=0 ∧ (∀ᶠx in 𝓝 (0:ℂ),F h ha (x,corr h ha x)=0) ∧
 ∀ᶠw in 𝓝 (0:E),F h ha w=0 → corr h ha w.1=w.2:=Classical.choose_spec (coordinates h ha)
def rate{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=x*(-(dc a:ℂ)+corr h ha x)
def core{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):E:=(x,corr h ha x)
lemma coreT{a:ℝ}(h:0<a)(ha:a<3):Tendsto (core h ha) (𝓝 0) (𝓝 0):=by
 have v:Tendsto (corr h ha) (𝓝 0) (𝓝 0):=by simpa only[(cs h ha).2.1] using (cs h ha).1.continuousAt.tendsto
 exact tendsto_id.prodMk_nhds v
theorem dispersion{a:ℝ}(h:0<a)(ha:a<3):∃R:ℂ→ℂ,AnalyticAt ℂ R 0 ∧ ∀x,rate h ha x= -(dc a:ℂ)*x+x^2*R x:=by
 let R:=dslope (corr h ha) 0;refine ⟨R,analyticAt_dslope.mpr (cs h ha).1,?_⟩;intro x
 have e:=sub_smul_dslope (corr h ha) 0 x;change (x-0)*R x=corr h ha x-corr h ha 0 at e;rw[sub_zero,(cs h ha).2.1,sub_zero] at e
 unfold rate;linear_combination -x*e
lemma base{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),K a (plus h ha w).1=w.1 ∧
 K a (minus h ha w).1=w.1 ∧ mix a (minus h ha w).1= -w.1*tau h ha w ∧ tau h ha w≠0 ∧
 IsUnit (S ha (plus h ha w)) ∧ IsUnit (S ha (minus h ha w)):=by
 have pt:Tendsto (plus h ha) (𝓝 0) (𝓝 0):=by simpa only[show (0:E)=(0,0) from rfl,pLine] using (pA h ha).continuousAt.tendsto
 have ln:Tendsto (fun w:E=>w.1) (𝓝 0) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 have tn:tau h ha 0≠0:=tLine h ha 0 ▸ bnn h
 filter_upwards[ln.eventually (true_pole h ha),ln.eventually (tvE h ha),pt.eventually (Double.both h ha),(ta h ha).continuousAt.tendsto.eventually_ne tn] with w wp wt uu t
 have k:K a (plus h ha w).1=w.1:=wp.1
 refine ⟨k,(Double.sameK a _).trans k,?_,t,uu⟩
 rw[show mix a (minus h ha w).1= -(plus h ha w).1 from Double.othermix a _];change -(tt h ha w.1)=_;rw[wt,neg_mul];rfl
lemma traces{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),w.1≠0 →
 ev ha (minus h ha w)=w.1^2*F h ha w ∧ W ha (minus h ha w) 0=w.1^2*AUV h ha w ∧ W ha (minus h ha w) 1=w.1^2*AH h ha w:=by
 filter_upwards[base h ha] with w v xn
 obtain ⟨_,k,c,t,_,u⟩:=v;obtain ⟨E,U,H⟩:=resolved_trace h ha u xn t k c (show (minus h ha w).2=w.1*y a w from rfl)
 refine ⟨E,U,H.trans ?_⟩;unfold AH;ring
lemma traceNonzero{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),AUV h ha w≠0 ∧ AH h ha w≠0 ∧ vertical h ha w≠0:=by
 have b:0<DC.b a:=by unfold DC.b;positivity
 have val:(DC.h a:ℂ)*((dc a:ℂ)+1/(2*(DC.b a:ℂ)))≠0:=by exact_mod_cast (mul_pos (DC.hp h.le ha) (add_pos (dcp h) (show 0<1/(2*DC.b a) by positivity))).ne'
 have vv:vertical h ha 0≠0:=vzero h ha ▸ neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (stiffnessP h ha).ne')
 have va:AnalyticAt ℂ (vertical h ha) 0:=((ContinuousLinearMap.apply ℂ ℂ ((0,1):E)).analyticAt _).comp (fullA h ha).fderiv
 exact ((analytic_traces h ha).1.continuousAt.tendsto.eventually_ne ((seed_values h ha).1 ▸ val)).and
   (((analytic_traces h ha).2.continuousAt.tendsto.eventually_ne ((seed_values h ha).2 ▸ val)).and (va.continuousAt.tendsto.eventually_ne vv))
theorem genuine_mode{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝[≠](0:ℂ),let p:=minus h ha (core h ha x)
 K a p.1=x ∧ p.2=rate h ha x ∧ IsUnit (S ha p) ∧ ev ha p=0 ∧ W ha p 0≠0 ∧ W ha p 1≠0 ∧
 mix a p.1/K a p.1*phi ha p 0+deriv (phi ha p) 0=0:=by
 have t:=coreT h ha
 filter_upwards[(t.eventually (base h ha)).filter_mono nhdsWithin_le_nhds,(t.eventually (traces h ha)).filter_mono nhdsWithin_le_nhds,
  (t.eventually (traceNonzero h ha)).filter_mono nhdsWithin_le_nhds,(cs h ha).2.2.1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x b tr nz zero nn
 have xn:x≠0:=nn
 obtain ⟨_,k,c,tn,_,u⟩:=b;obtain ⟨e,l,hor⟩:=tr xn
 let p:=minus h ha (core h ha x)
 have mc:mix a p.1≠0:=c ▸ mul_ne_zero (neg_ne_zero.mpr xn) tn
 have evz:ev ha p=0:=e.trans (by change x^2*F h ha (x,corr h ha x)=0;rw[zero,mul_zero])
 refine ⟨k,rfl,u,evz,l ▸ mul_ne_zero (pow_ne_zero 2 xn) nz.1,hor ▸ mul_ne_zero (pow_ne_zero 2 xn) nz.2.1,?_⟩
 exact (physical_robin h ha u mc (k ▸ xn)).2.trans evz
end AdS4CFT3.Planar.Hydro.Charge
