import AdS4CFT3.HydroSoundPoles
/-! # Nonvanishing physical mode and the independent regular spectator
Resolved UV response and horizon amplitude remain nonzero in both acoustic
directions. Crucially it is the independent even (Robin) complementary
source, not the complementary axial source, which must be excluded here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
open Variation
def Cp{a:ℝ}(h:0<a)(ha:a<3)(v:E):=mix a (tt h ha (v.1^2))
def Tc{a:ℝ}(h:0<a)(ha:a<3)(v:E):=tc h ha (v.1^2)
def negArg{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=Double.other a (arg h ha α v)
def nHat{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=v.1*Double.Jsrc ha (arg h ha α v)-
 (v.1^6/(2*Cp h ha v)+Cp h ha v)*H h ha α v
def horHat{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):= -(zed α v+v.1^3/(2*Cp h ha v))*(v.1^2+Cp h ha v)
def specHat{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=((zed α v)^2+1/2)*src ha (negArg h ha α v)+Double.Jsrc ha (negArg h ha α v)/(2*Tc h ha v)
def vert{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):=fderiv ℂ (D h ha α) v ((0,1):E)
lemma C0{a:ℝ}(h:0<a)(ha:a<3):Cp h ha 0=c0 a:=by unfold Cp mix;rw[sq0,tzero,add_zero]
lemma Tc0{a:ℝ}(h:0<a)(ha:a<3):Tc h ha 0=(DC.b a:ℂ):=by unfold Tc;rw[sq0,tv0,tE h];unfold DC.b c0;push_cast;rfl
lemma bnn{a:ℝ}(h:0<a):(DC.b a:ℂ)≠0:=by unfold DC.b;exact_mod_cast (by positivity:4*a/(3*(1+a))≠(0:ℝ))
lemma cA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (Cp h ha) 0:=analyticAt_const.fun_add ((sq0 ▸ tA h ha).comp (f:=fun v:E=>v.1^2) (x:=0) sqA)
lemma TcA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (Tc h ha) 0:=(sq0 ▸ taA h ha).comp (f:=fun v:E=>v.1^2) (x:=0) sqA
lemma negA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (negArg h ha α) 0:=(Double.opA a _).comp (argA h ha α)
lemma neg0{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):negArg h ha α 0=Double.zeroO a:=by unfold negArg;rw[arg0];rfl
lemma vertA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (vert h ha α) 0:=((ContinuousLinearMap.apply ℂ ℂ ((0,1):E)).analyticAt _).comp (DA h ha α).fderiv
lemma vert0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):vert h ha α 0= -1:=by
 unfold vert;rw[(derivative h ha ac).hasFDerivAt.fderiv];change -((diff a:ℂ)/2)*0-1= -1;ring
lemma nA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (nHat h ha α) 0:=by
 have j:=((arg0 h ha α ▸ Double.normalA ha (Sunit0 ha))).comp (f:=arg h ha α) (x:=0) (argA h ha α)
 have dn:2*Cp h ha 0≠0:=by rw[C0];exact mul_ne_zero (by norm_num) (cn h)
 exact (analyticAt_fst.fun_mul j).fun_sub (((((analyticAt_fst.fun_pow 6).fun_div (analyticAt_const.fun_mul (cA h ha)) dn).fun_add (cA h ha))).fun_mul (HA h ha α))
lemma horA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (horHat h ha α) 0:=by
 have dn:2*Cp h ha 0≠0:=by rw[C0];exact mul_ne_zero (by norm_num) (cn h)
 exact (((zA α).fun_add ((analyticAt_fst.fun_pow 3).fun_div (analyticAt_const.fun_mul (cA h ha)) dn)).neg).fun_mul (sqA.fun_add (cA h ha))
lemma specA{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ):AnalyticAt ℂ (specHat h ha α) 0:=by
 have na:=negA h ha α
 have mm:=Double.complementary_unit h ha
 have s:=((neg0 h ha α ▸ Double.sourceA ha mm)).comp (f:=negArg h ha α) (x:=0) na
 have j:=((neg0 h ha α ▸ Double.normalA ha mm)).comp (f:=negArg h ha α) (x:=0) na
 exact ((((zA α).fun_pow 2).fun_add analyticAt_const).fun_mul s).fun_add (j.fun_div (analyticAt_const.fun_mul (TcA h ha)) (by rw[Tc0];exact mul_ne_zero (by norm_num) (bnn h)))
lemma chart_values{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 nHat h ha α 0= -c0 a*α ∧ horHat h ha α 0= -c0 a*α ∧ specHat h ha α 0= -1/(2*(DC.h a:ℂ)):=by
 refine ⟨?_,?_,?_⟩
 · unfold nHat;rw[C0,H0];change 0*_-((0:ℂ)^6/(2*c0 a)+c0 a)*α=_;ring
 · unfold horHat;rw[za0,C0];change -(α+(0:ℂ)^3/(2*c0 a))*((0:ℂ)^2+c0 a)=_;ring
 · unfold specHat;rw[za0,ac,zero_mul,zero_add,Tc0,neg0,(Double.spectator h ha).2.1]
   field_simp[bnn h,Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'] <;> ring
lemma chart_nonzero{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):∀ᶠv in 𝓝 (0:E),
 nHat h ha α v≠0 ∧ horHat h ha α v≠0 ∧ specHat h ha α v≠0 ∧ vert h ha α v≠0 ∧ Cp h ha v≠0 ∧ Tc h ha v≠0 ∧
 IsUnit (S ha (arg h ha α v)) ∧ IsUnit (S ha (negArg h ha α v)):=by
 have an:α≠0:=by rintro rfl;norm_num at ac
 have nn: -c0 a*α≠0:=mul_ne_zero (neg_ne_zero.mpr (cn h)) an
 have sn: -(1:ℂ)/(2*(DC.h a:ℂ))≠0:=div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'))
 obtain ⟨i,j,k⟩:=chart_values h ha ac
 have pt:Tendsto (arg h ha α) (𝓝 0) (𝓝 0):=by simpa only[arg0] using (argA h ha α).continuousAt.tendsto
 have vn:vert h ha α 0≠0:=by rw[vert0 h ha ac];norm_num
 have cpn:Cp h ha 0≠0:=C0 h ha ▸ cn h
 have tnn:Tc h ha 0≠0:=Tc0 h ha ▸ bnn h
 filter_upwards[(nA h ha α).continuousAt.tendsto.eventually_ne (i ▸ nn),(horA h ha α).continuousAt.tendsto.eventually_ne (j ▸ nn),
  (specA h ha α).continuousAt.tendsto.eventually_ne (k ▸ sn),(vertA h ha α).continuousAt.tendsto.eventually_ne vn,
  (cA h ha).continuousAt.tendsto.eventually_ne cpn,(TcA h ha).continuousAt.tendsto.eventually_ne tnn,
  pt.eventually (Double.both h ha)] with v n l s d c t both
 exact ⟨n,l,s,d,c,t,both⟩
theorem trace_factorization{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):∀ᶠv in 𝓝 (0:E),v.1≠0→
 W ha (arg h ha α v) 0=v.1*nHat h ha α v ∧ W ha (arg h ha α v) 1=v.1*horHat h ha α v ∧
 ev ha (negArg h ha α v)=v.1^2*specHat h ha α v:=by
 filter_upwards[chart h ha α,chart_nonzero h ha ac] with v ch nz q
 obtain ⟨_,_,_,_,cp,tc,u,_⟩:=nz
 have k:=ch.1;have so:=ch.2.2.1
 have co:mix a (arg h ha α v).1=Cp h ha v:=rfl
 have k':K a (negArg h ha α v).1=v.1^2:=(Double.sameK a _).trans k
 have cm:mix a (negArg h ha α v).1= -(v.1^2*Tc h ha v):=(Double.othermix a _).trans (congrArg Neg.neg ch.2.1)
 refine ⟨?_,?_,?_⟩
 · rw[W0 ha u,so];unfold beta nHat;rw[k,co];ring
 · rw[horizon];unfold beta horHat;rw[k,co];change -(v.1*zed α v+_)*_=_;ring
 · unfold ev beta specHat;rw[k',cm];change ((v.1*zed α v)^2+_)*_ - _=_
   field_simp[q,tc] <;> ring
end AdS4CFT3.Planar.Hydro.Sound
