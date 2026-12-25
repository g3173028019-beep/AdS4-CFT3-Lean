import AdS4CFT3.HydroSoundPolar
import AdS4CFT3.HydroQuarticCoefficient
/-! # Resolving the double sound crossing in physical momentum
We do not divide a dispersion series by momentum.  The exact Evans function
of the Robin problem factors by q³ as an analytic identity on a full complex
two-dimensional neighborhood.  Its two nonzero simple directions are the
acoustic roots. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
open Variation
def zed(α:ℂ)(v:E):=α+v.2
def arg{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):E:=(tt h ha (v.1^2),v.1*zed α v)
def H{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=zed α v*gm ha (arg h ha α v)+v.1*tc h ha (v.1^2)*hm ha (arg h ha α v)
def Jhat{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=Double.Jsrc ha (arg h ha α v)/(2*mix a (arg h ha α v).1)
def D{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=((zed α v)^2+1/2)*H h ha α v-v.1*Jhat h ha α v
lemma zA(α:ℂ):AnalyticAt ℂ (zed α) 0:=analyticAt_const.fun_add analyticAt_snd
lemma za0(α:ℂ):zed α 0=α:=by simp[zed]
lemma arg0{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):arg h ha α 0=0:=by apply Prod.ext <;> simp[arg,tzero]
lemma tA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (tt h ha) 0:=analyticAt_fst.comp (f:=curve h ha) (x:=0) (curveA h ha)
lemma taA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (tc h ha) 0:=by
 unfold tc;exact analyticAt_const.fun_div (analyticAt_const.fun_add (tA h ha)) (by rw[tzero,add_zero];exact cn h)
lemma sqA:AnalyticAt ℂ (fun v:E=>v.1^2) 0:=analyticAt_fst.fun_pow 2
lemma sq0:((0:E).1)^2=0:=by simp
lemma argA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (arg h ha α) 0:=by
 exact ((sq0 ▸ tA h ha).comp (f:=fun v:E=>v.1^2) (x:=0) sqA).prod (analyticAt_fst.fun_mul (zA α))
lemma HA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (H h ha α) 0:=by
 have pt:=argA h ha α
 have g:=((arg0 h ha α ▸ gA ha)).comp (f:=arg h ha α) (x:=0) pt
 have m:=((arg0 h ha α ▸ hA ha)).comp (f:=arg h ha α) (x:=0) pt
 exact ((zA α).fun_mul g).fun_add ((analyticAt_fst.fun_mul ((sq0 ▸ taA h ha).comp (f:=fun v:E=>v.1^2) (x:=0) sqA)).fun_mul m)
lemma JA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (Jhat h ha α) 0:=by
 have pt:=argA h ha α
 have j:=((arg0 h ha α ▸ Double.normalA ha (Sunit0 ha))).comp (f:=arg h ha α) (x:=0) pt
 exact j.fun_div (analyticAt_const.fun_mul (analyticAt_const.fun_add (analyticAt_fst.comp pt))) (by rw[arg0];simp[mix,cn h])
lemma DA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (D h ha α) 0:=
 ((((zA α).fun_pow 2).fun_add analyticAt_const).fun_mul (HA h ha α)).fun_sub (analyticAt_fst.fun_mul (JA h ha α))
lemma H0{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):H h ha α 0=α:=by unfold H;rw[arg0,gm0,za0];simp
lemma Jhat0{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):Jhat h ha α 0=(diff a:ℂ)/2:=by unfold Jhat;rw[arg0,Double.J0];change 1/(2*(c0 a+0))=(diff a:ℂ)/2;rw[add_zero];unfold diff c0;push_cast;field_simp[show 1+(a:ℂ)≠0 by exact_mod_cast (show 1+a≠0 by positivity)] <;> ring
lemma D0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):D h ha α 0=0:=by unfold D;rw[za0,ac];simp
lemma chart{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):∀ᶠv in 𝓝 (0:E),
 K a (arg h ha α v).1=v.1^2 ∧ (arg h ha α v).1=v.1^2*tc h ha (v.1^2) ∧
 src ha (arg h ha α v)=v.1*H h ha α v ∧ ev ha (arg h ha α v)=v.1^3*D h ha α v:=by
 have qt:Tendsto (fun v:E=>v.1^2) (𝓝 0) (𝓝 0):=sq0 ▸ sqA.continuousAt.tendsto
 have pt:Tendsto (arg h ha α) (𝓝 0) (𝓝 0):=by simpa only[arg0] using (argA h ha α).continuousAt.tendsto
 filter_upwards[qt.eventually (true_pole h ha),qt.eventually (tvE h ha),pt.eventually (sform ha)] with v ok te se
 have k:K a (arg h ha α v).1=v.1^2:=ok.1
 have t:(arg h ha α v).1=v.1^2*tc h ha (v.1^2):=te
 have srcE:src ha (arg h ha α v)=v.1*H h ha α v:=by
   unfold H;rw[se];change ((v.1*zed α v)*gm ha _+(arg h ha α v).1*hm ha _) = _;rw[t];ring
 refine ⟨k,t,srcE,?_⟩;unfold ev beta D Jhat;rw[k,srcE];change ((v.1*zed α v)^2+v.1^2/2)*_ - _=_
 ring
def derivMap(a:ℝ):E→L[ℂ]ℂ:= -((diff a:ℂ)/2) • fstL-sndL
lemma derivative{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 HasStrictFDerivAt (D h ha α) (derivMap a) 0:=by
 have fst:HasStrictFDerivAt (fun v:E=>v.1) fstL 0:=hasStrictFDerivAt_fst
 have snd:HasStrictFDerivAt (fun v:E=>v.2) sndL 0:=hasStrictFDerivAt_snd
 let head:=fun v:E=>(2*α+v.2)*H h ha α v
 have headA:AnalyticAt ℂ head 0:=(analyticAt_const.fun_add analyticAt_snd).fun_mul (HA h ha α)
 have dE:D h ha α=(fun v:E=>v.2*head v-v.1*Jhat h ha α v):=by
   funext v;unfold D zed;dsimp only[head];linear_combination (norm:=ring) H h ha α v*ac
 rw[dE]
 apply ((snd.fun_mul headA.hasStrictFDerivAt).fun_sub (fst.fun_mul (JA h ha α).hasStrictFDerivAt)).congr_fderiv
 apply ContinuousLinearMap.ext;intro u
 change (0:ℂ)*fderiv ℂ head 0 u+head 0*u.2-((0:ℂ)*fderiv ℂ (Jhat h ha α) 0 u+Jhat h ha α 0*u.1)= -((diff a:ℂ)/2)*u.1-u.2
 have hh:head 0=2*α*α:=by dsimp only[head];rw[H0];change (2*α+0)*α=_;ring
 rw[hh,Jhat0,zero_mul,zero_add,zero_mul,zero_add];linear_combination (norm:=ring) 2*u.2*ac
end AdS4CFT3.Planar.Hydro.Sound
