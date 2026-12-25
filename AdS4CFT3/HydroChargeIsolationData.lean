import AdS4CFT3.HydroChargeResponse
import AdS4CFT3.HydroPolarSpecial
/-! # Complementary low-frequency source as a monic polynomial with variable coefficients
The coefficients depend on the *unscaled* physical variables (x=q²,s)
through actual radial solutions. They stay regular even if s/x is unbounded:
thus a root bound excludes extra frequency scales rather than assuming them. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge.Iso
open Sound Variation
def pp{a:ℝ}(h:0<a)(ha:a<3)(p:E):E:=(tt h ha p.1,p.2)
def mm{a:ℝ}(h:0<a)(ha:a<3)(p:E):=Double.other a (pp h ha p)
def ss{a:ℝ}(h:0<a)(ha:a<3)(p:E):=src ha (mm h ha p)
def M{a:ℝ}(h:0<a)(ha:a<3)(p:E):=mom ha 0 (mm h ha p)
def coeffA{a:ℝ}(h:0<a)(ha:a<3)(p:E):=(M h ha p+(1-tau h ha p)/tau h ha p-ss h ha p/(2*tau h ha p))/ss h ha p
def coeffB{a:ℝ}(h:0<a)(ha:a<3)(p:E):=M h ha p/(2*tau h ha p*ss h ha p)
def H{a:ℝ}(h:0<a)(ha:a<3)(p:E)(z:ℂ):=z^2-coeffA h ha p*z-coeffB h ha p
def special(a:ℝ):ℂ:=1/(2*(DC.b a:ℂ))
def reparam(z:ℂ)(w:E):E:=(w.1,w.1*(z+w.2))
def chartH{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ)(w:E):=H h ha (reparam z w) (z+w.2)
lemma p0{a:ℝ}(h:0<a)(ha:a<3):pp h ha 0=0:=by apply Prod.ext <;> simp[pp,tzero]
lemma m0{a:ℝ}(h:0<a)(ha:a<3):mm h ha 0=Double.zeroO a:=by unfold mm;rw[p0];rfl
lemma ppA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (pp h ha) 0:=((tA h ha).comp (f:=fun p:E=>p.1) (x:=0) analyticAt_fst).prod analyticAt_snd
lemma mmA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (mm h ha) 0:=(Double.opA a _).comp (ppA h ha)
lemma ss0{a:ℝ}(h:0<a)(ha:a<3):ss h ha 0=1/(DC.h a:ℂ):=by unfold ss;rw[m0,(Double.spectator h ha).1]
lemma sA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (ss h ha) 0:=((m0 h ha ▸ Double.sourceA ha (Double.complementary_unit h ha))).comp (f:=mm h ha) (x:=0) (mmA h ha)
lemma MA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (M h ha) 0:=by
 have qa:AnalyticAt ℂ (mom ha 0) (Double.zeroO a):=(Hor.RN.Kernel.avgCLM.analyticAt _).comp (analyticAt_const.fun_mul (Double.local_fields ha (Double.complementary_unit h ha)).1)
 exact ((m0 h ha ▸ qa)).comp (f:=mm h ha) (x:=0) (mmA h ha)
lemma nz{a:ℝ}(h:0<a)(ha:a<3):ss h ha 0≠0 ∧ tau h ha 0≠0:=⟨ss0 h ha ▸ div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'),tLine h ha 0 ▸ bnn h⟩
lemma coA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (coeffA h ha) 0 ∧ AnalyticAt ℂ (coeffB h ha) 0:=by
 obtain ⟨s,t⟩:=nz h ha
 have tn:2*tau h ha 0≠0:=mul_ne_zero (by norm_num) t
 refine ⟨((((MA h ha).fun_add ((analyticAt_const.fun_sub (ta h ha)).fun_div (ta h ha) t)).fun_sub ((sA h ha).fun_div (analyticAt_const.fun_mul (ta h ha)) tn)).fun_div (sA h ha) s),?_⟩
 exact (MA h ha).fun_div ((analyticAt_const.fun_mul (ta h ha)).fun_mul (sA h ha)) (mul_ne_zero tn s)
lemma cvalues{a:ℝ}(h:0<a)(ha:a<3):
 coeffA h ha 0=special a-(dc a:ℂ) ∧ coeffB h ha 0=special a*(dc a:ℂ):=by
 have m:M h ha 0=(dc a:ℂ)/(DC.h a:ℂ):=by unfold M;rw[m0,seedM h ha]
 have t:tau h ha 0=(DC.b a:ℂ):=tLine h ha 0
 have hp:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 unfold coeffA coeffB special;rw[m,t,ss0];constructor <;> field_simp[hp,bnn h] <;> unfold dc <;> rw[hb h] <;> push_cast <;> ring
lemma H0{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):H h ha 0 z=(z+(dc a:ℂ))*(z-special a):=by unfold H;rw[(cvalues h ha).1,(cvalues h ha).2];ring
lemma hA{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):AnalyticAt ℂ (fun (t:E × ℂ)=>H h ha t.1 t.2) (0,z):=by
 have x:AnalyticAt ℂ (fun (t:E × ℂ)=>t.1) ((0:E),z):=analyticAt_fst
 have y:AnalyticAt ℂ (fun (t:E × ℂ)=>t.2) ((0:E),z):=analyticAt_snd
 have aa:=((coA h ha).1).comp (f:=fun (t:E × ℂ)=>t.1) (x:=((0:E),z)) x
 have bb:=((coA h ha).2).comp (f:=fun (t:E × ℂ)=>t.1) (x:=((0:E),z)) x
 exact (((y.fun_pow 2).fun_sub (aa.fun_mul y)).fun_sub bb)
lemma re0(z:ℂ):reparam z 0=0:=by apply Prod.ext <;> simp[reparam]
lemma reA(z:ℂ):AnalyticAt ℂ (reparam z) 0:=analyticAt_fst.prod (analyticAt_fst.fun_mul (analyticAt_const.fun_add analyticAt_snd))
lemma chartA{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):AnalyticAt ℂ (chartH h ha z) 0:=by
 have ra:=reA z;have zA:AnalyticAt ℂ (fun w:E=>z+w.2) 0:=analyticAt_const.fun_add analyticAt_snd
 have a:=((re0 z ▸ (coA h ha).1)).comp (f:=reparam z) (x:=0) ra
 have b:=((re0 z ▸ (coA h ha).2)).comp (f:=reparam z) (x:=0) ra
 exact (((zA.fun_pow 2).fun_sub (a.fun_mul zA)).fun_sub b)
lemma realparams{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),K a (mm h ha p).1=p.1 ∧ mix a (mm h ha p).1= -p.1*tau h ha p ∧
 tau h ha p≠0 ∧ ss h ha p≠0 ∧ IsUnit (S ha (mm h ha p)):=by
 have q:Tendsto (fun w:E=>w.1) (𝓝 0) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 have pt:Tendsto (pp h ha) (𝓝 0) (𝓝 0):=by simpa only[p0] using (ppA h ha).continuousAt.tendsto
 filter_upwards[q.eventually (true_pole h ha),q.eventually (tvE h ha),pt.eventually (Double.both h ha),
  (ta h ha).continuousAt.tendsto.eventually_ne (nz h ha).2,(sA h ha).continuousAt.tendsto.eventually_ne (nz h ha).1] with p k te u tn sn
 refine ⟨(Double.sameK a _).trans k.1,?_,tn,sn,u.2⟩;unfold mm;rw[Double.othermix];change -(tt h ha p.1)= -p.1*tc h ha p.1;rw[te,neg_mul]
lemma mode_source{a:ℝ}(h:0<a)(ha:a<3):∀ᶠp in 𝓝 (0:E),p.1≠0 →
 ev ha (mm h ha p)=p.1^2*ss h ha p*H h ha p (p.2/p.1):=by
 filter_upwards[realparams h ha] with p c xn
 have est:(mm h ha p).2=p.1*(p.2/p.1):=by change p.2=_;field_simp[xn]
 have e:=(resolved_trace h ha c.2.2.2.2 xn c.2.2.1 c.1 c.2.1 est).1
 rw[e];unfold H coeffA coeffB resolved;change _=p.1^2*ss h ha p*_
 change p.1^2*((p.2/p.1+1/(2*tau h ha p))*(p.2/p.1*ss h ha p-M h ha p)-p.2/p.1*(1-tau h ha p)/tau h ha p)=_
 field_simp[c.2.2.1,c.2.2.2.1,xn] <;> ring
end AdS4CFT3.Planar.Hydro.Charge.Iso
