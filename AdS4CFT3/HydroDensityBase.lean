import AdS4CFT3.HydroChargeIsolationData
import AdS4CFT3.HydroChargeEinstein
/-! # The actual longitudinal response away from its poles
A single exact radial moment resolves both the physical UV Robin source
and its conjugate trace. The same two-source response is used at fixed
acoustic frequency ratio, fixed diffusion ratio, and at strictly zero frequency. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 645000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Charge Sound Variation
open Charge.Iso (pp mm)
theorem moments{a:ℝ}(h:0<a)(ha:a<3){p:E}(u:IsUnit (S ha p))(cn:mix a p.1≠0)(kn:K a p.1≠0):
 let x:=K a p.1;let c:=mix a p.1;let s:=p.2;let b:=beta a p;let Z:=src ha p;let M:=mom ha 0 p
 ev ha p=(s-b)*(s*Z-x*M)+s*x*(x+c)/c ∧ W ha p 0=(s-b)*(x*Z+2*c*M)-2*s*(x+c):=by
 have j:=radial_moment h ha u cn
 dsimp only;unfold ev beta;rw[W0 ha u];unfold beta
 constructor
 · field_simp[cn];linear_combination (norm:=ring) -(K a p.1)*j
 · field_simp[cn];linear_combination (norm:=ring) 2*mix a p.1*j
theorem static_mode{a:ℝ}(h:0<a)(ha:a<3){p:E}(u:IsUnit (S ha p))(cn:mix a p.1≠0)(kn:K a p.1≠0)(sn:p.2=0)(mn:mom ha 0 p≠0):
 ev ha p=(K a p.1)^3*mom ha 0 p/(2*mix a p.1) ∧
 K a p.1*mode ha p= -2*mix a p.1-K a p.1*src ha p/mom ha 0 p:=by
 have m:=moments h ha u cn kn;dsimp only at m;rw[sn] at m
 have e:ev ha p=(K a p.1)^3*mom ha 0 p/(2*mix a p.1):=by rw[m.1];unfold beta;ring
 refine ⟨e,?_⟩;unfold mode;rw[m.2,e];unfold beta;field_simp[kn,cn,mn] <;> ring
def cP{a:ℝ}(h:0<a)(ha:a<3)(w:E):=mix a (pp h ha w).1
lemma cPA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (cP h ha) 0:=analyticAt_const.fun_add (analyticAt_fst.comp (Charge.Iso.ppA h ha))
lemma cp0{a:ℝ}(h:0<a)(ha:a<3):cP h ha 0=c0 a:=by unfold cP;rw[Charge.Iso.p0];simp[mix]
lemma pars{a:ℝ}(h:0<a)(ha:a<3):∀ᶠw in 𝓝 (0:E),
 K a (pp h ha w).1=w.1 ∧ cminus a (pp h ha w)= -w.1*tau h ha w ∧ tau h ha w≠0 ∧
 cP h ha w≠0 ∧ gap a (pp h ha w)≠0 ∧ IsUnit (S ha (pp h ha w)) ∧ IsUnit (S ha (mm h ha w)):=by
 have t:Tendsto (pp h ha) (𝓝 0) (𝓝 0):=by simpa only[Charge.Iso.p0] using (Charge.Iso.ppA h ha).continuousAt.tendsto
 have ga:ContinuousAt (fun w:E=>cP h ha w+w.1*tau h ha w) 0:=(cPA h ha).continuousAt.add (continuousAt_fst.mul (ta h ha).continuousAt)
 have n:cP h ha 0+(0:E).1*tau h ha 0≠0:=by rw[cp0];change c0 a+(0:ℂ)*_≠0;simp[cn h]
 filter_upwards[Charge.Iso.realparams h ha,t.eventually (Double.both h ha),ga.tendsto.eventually_ne n,
 (cPA h ha).continuousAt.tendsto.eventually_ne (cp0 h ha ▸ cn h)] with w r uu g cp
 have k:K a (pp h ha w).1=w.1:=(Double.sameK a _).symm.trans r.1
 have m:cminus a (pp h ha w)= -w.1*tau h ha w:=r.2.1
 refine ⟨k,m,r.2.2.1,cp,?_,uu⟩;unfold gap;rw[m];change cP h ha w- -w.1*tau h ha w≠0
 rw[neg_mul,sub_neg_eq_add];exact g
abbrev T:=E × E × ℂ
def pack(a:ℝ)(ν:ℂ)(v:E)(z:T):E:=
 let x:=z.1.1;let c:=z.1.2;let τ:=z.2.1.1;let U:=z.2.1.2;let V:=z.2.2;let gap:=c+x*τ
 (-(4:ℂ)/(3*gap)*(lin c ν v*U-x*lin (-x*τ) ν v*V),
 (-τ*lin c ν v*U-c*lin (-x*τ) ν v*V)/(ν*gap)-(a:ℂ)*v.1/(2*ν))
def frozen(a:ℝ)(ν:ℂ)(v:E)(U V:ℂ):E:=pack a ν v ((0,c0 a),((DC.b a:ℂ),U),V)
lemma packC{a:ℝ}(h:0<a){ν:ℂ}(nn:ν≠0)(v:E)(U V:ℂ):
 ContinuousAt (pack a ν v) ((0,c0 a),((DC.b a:ℂ),U),V):=by
 unfold pack lin;dsimp only
 fun_prop (disch:=first | simpa only[zero_mul,add_zero] using mul_ne_zero (by norm_num : (3:ℂ)≠0) (cn h) | simpa only[zero_mul,add_zero] using mul_ne_zero nn (cn h) | positivity | assumption)
theorem measured{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E){ι:Type*}{l:Filter ι}{w:ι→E}{U V:ℂ}
 (wt:Tendsto w l (𝓝 0))(pt:Tendsto (fun t=>(w t).1*mode ha (pp h ha (w t))) l (𝓝 U))
 (mt:Tendsto (fun t=>mode ha (mm h ha (w t))) l (𝓝 V)):
 Tendsto (fun t=>drive ha ν (pp h ha (w t)) v) l (𝓝 (frozen a ν v U V)):=by
 have x:Tendsto (fun t=>(w t).1) l (𝓝 0):=(continuous_fst.continuousAt.tendsto.comp wt)
 have c:Tendsto (fun t=>cP h ha (w t)) l (𝓝 (c0 a)):=by rw[←cp0 h ha];exact (cPA h ha).continuousAt.tendsto.comp wt
 have τ:Tendsto (fun t=>tau h ha (w t)) l (𝓝 (DC.b a:ℂ)):=by rw[←tLine h ha 0];exact (ta h ha).continuousAt.tendsto.comp wt
 have z:=(x.prodMk_nhds c).prodMk_nhds ((τ.prodMk_nhds pt).prodMk_nhds mt)
 apply ((packC h nn v U V).tendsto.comp z).congr'
 filter_upwards[wt.eventually (pars h ha)] with i r
 let p:=pp h ha (w i);let k:=(w i).1;let τ:=tau h ha (w i);let c:=cP h ha (w i)
 have g:gap a p=c+k*τ:=by unfold gap;rw[r.2.1];change c- -k*τ=_;ring
 change pack a ν v ((k,c),(τ,k*mode ha p),mode ha (Double.other a p))=drive ha ν p v
 unfold pack drive;rw[r.1,r.2.1,g];apply Prod.ext
 · change -4/(3*(c+k*τ))*(lin c ν v*(k*mode ha p)-k*lin (-k*τ) ν v*mode ha (Double.other a p))= -(4*k)/(3*(c+k*τ))*(lin c ν v*mode ha p-lin (-k*τ) ν v*mode ha (Double.other a p));ring
 · change (-τ*lin c ν v*(k*mode ha p)-c*lin (-k*τ) ν v*mode ha (Double.other a p))/(ν*(c+k*τ))-(a:ℂ)*v.1/(2*ν)=(-k*τ*lin c ν v*mode ha p-c*lin (-k*τ) ν v*mode ha (Double.other a p))/(ν*(c+k*τ))-(a:ℂ)*v.1/(2*ν);ring
lemma on_shell{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0):
 ∀ᶠw in 𝓝 (0:E),w.1≠0 → ev ha (pp h ha w)≠0 → ev ha (mm h ha w)≠0 → ∀v:E,
 physicalRows ha ν (pp h ha w) v (drive ha ν (pp h ha w) v) (amp ha ν (pp h ha w) v) (amp ha ν (mm h ha w) v):=by
 filter_upwards[pars h ha] with w r xn e f v
 obtain ⟨k,c,t,cp,g,u,m⟩:=r
 exact forced_rows h ha nn u m cp (c ▸ mul_ne_zero (neg_ne_zero.mpr xn) t) g e f v
end AdS4CFT3.Planar.Hydro.Density
