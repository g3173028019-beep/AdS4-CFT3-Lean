import AdS4CFT3.HydroChargeMoment
import AdS4CFT3.HydroSoundResidueData
/-! # Diffusive blow-up of the genuine charged longitudinal source
Set x=q², s=x y and use the complementary mixed sector. The full radial
source divided by x² is analytic. At x=0 it has exactly two simple roots:
the physical heat/charge diffusion root and an opposite-sign Darboux root
whose leading horizon amplitude vanishes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Charge
open Sound Variation
def dc(a:ℝ):ℝ:=1-DC.b a/2
def y(a:ℝ)(w:E):= -(dc a:ℂ)+w.2
def tau{a:ℝ}(h:0<a)(ha:a<3)(w:E):=tc h ha w.1
def plus{a:ℝ}(h:0<a)(ha:a<3)(w:E):E:=(tt h ha w.1,w.1*y a w)
def minus{a:ℝ}(h:0<a)(ha:a<3)(w:E):=Double.other a (plus h ha w)
def F{a:ℝ}(h:0<a)(ha:a<3)(w:E):=resolved (y a w) (tau h ha w) (src ha (minus h ha w)) (mom ha 0 (minus h ha w))
def AUV{a:ℝ}(h:0<a)(ha:a<3)(w:E):=uvHat (y a w) (tau h ha w) (src ha (minus h ha w)) (mom ha 0 (minus h ha w))
def AH{a:ℝ}(h:0<a)(ha:a<3)(w:E):= -(y a w-1/(2*tau h ha w))*(1-tau h ha w)
lemma dc_formula{a:ℝ}(h:0<a):dc a=(3+a)/(3*(1+a)):=by unfold dc DC.b;field_simp[show 1+a≠0 by positivity] <;> ring
lemma dcp{a:ℝ}(h:0<a):0<dc a:=by rw[dc_formula h];positivity
lemma hb{a:ℝ}(h:0<a):DC.h a=1-DC.b a:=by rw[←DC.tip h.le];unfold DC.zeroMode;ring
lemma pLine{a:ℝ}(h:0<a)(ha:a<3)(n:ℂ):plus h ha (0,n)=0:=by apply Prod.ext <;> simp[plus,tzero]
lemma mLine{a:ℝ}(h:0<a)(ha:a<3)(n:ℂ):minus h ha (0,n)=Double.zeroO a:=by unfold minus;rw[pLine];rfl
lemma tLine{a:ℝ}(h:0<a)(ha:a<3)(n:ℂ):tau h ha (0,n)=(DC.b a:ℂ):=by change tc h ha 0=_;rw[tv0,tE h];unfold DC.b c0;push_cast;rfl
lemma seedM{a:ℝ}(h:0<a)(ha:a<3):mom ha 0 (Double.zeroO a)=(dc a:ℂ)/(DC.h a:ℂ):=by
 let aF:=fun u:ℝ=>((u:ℂ)-(DC.b a:ℂ)*(u:ℂ)^2/2)/(DC.h a:ℂ)
 have d(u:ℝ):HasDerivAt aF ((1-(DC.b a:ℂ)*(u:ℂ))/(DC.h a:ℂ)) u:=by
   have id:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
   apply ((id.fun_sub (((id.fun_pow 2).const_mul (DC.b a:ℂ)).div_const 2)).div_const _).congr_deriv;ring
 have hod(u:ℝ)(hu:u∈Icc (0:ℝ) 1):DC.lift (Y ha (Double.zeroO a)) u=(1-(DC.b a:ℂ)*(u:ℂ))/(DC.h a:ℂ):=by
   rw[fld_eq ha _ hu,Double.static_equal h ha hu];unfold Double.zz DC.zeroMode;push_cast;rfl
 have inte:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun u hu=>(d u).congr_deriv (hod u (by simpa only[uIcc_of_le zero_le_one] using hu)).symm) ((DC.liftC (Y ha (Double.zeroO a))).intervalIntegrable ..)
 unfold mom;rw[pow_zero,one_mul];change (∫u in (0:ℝ)..1,DC.lift (Y ha (Double.zeroO a)) u)=_
 rw[inte];unfold aF dc;push_cast;ring
lemma line_factor{a:ℝ}(h:0<a)(ha:a<3)(n:ℂ):F h ha (0,n)=n*(n-(dc a:ℂ)-1/(2*(DC.b a:ℂ)))/(DC.h a:ℂ):=by
 unfold F;rw[mLine,tLine,(Double.spectator h ha).1,seedM h ha];unfold resolved y;dsimp only
 have hv:1-(DC.b a:ℂ)=(DC.h a:ℂ):=by exact_mod_cast (hb h).symm
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 field_simp[hn,bnn h];unfold dc;push_cast;rw[hb h];push_cast;ring
lemma seed_values{a:ℝ}(h:0<a)(ha:a<3):
 AUV h ha 0=(DC.h a:ℂ)*((dc a:ℂ)+1/(2*(DC.b a:ℂ))) ∧ AH h ha 0=(DC.h a:ℂ)*((dc a:ℂ)+1/(2*(DC.b a:ℂ))):=by
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 have eq0:(0:E)=(0,0):=rfl
 constructor
 · unfold AUV;rw[eq0,tLine,mLine,(Double.spectator h ha).1,seedM h ha];unfold uvHat y;dsimp only;field_simp[hn,bnn h];unfold dc;rw[hb h];push_cast;ring
 · unfold AH;rw[eq0,tLine];unfold y;dsimp only;rw[hb h];push_cast;ring
lemma yA(a:ℝ):AnalyticAt ℂ (y a) 0:=analyticAt_const.fun_add analyticAt_snd
lemma pA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (plus h ha) 0:=((tA h ha).comp (f:=fun w:E=>w.1) (x:=0) analyticAt_fst).prod (analyticAt_fst.fun_mul (yA a))
lemma mA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (minus h ha) 0:=(Double.opA a _).comp (pA h ha)
lemma ta{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (tau h ha) 0:=(taA h ha).comp (f:=fun w:E=>w.1) (x:=0) analyticAt_fst
lemma m0A{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (fun w=>mom ha 0 (minus h ha w)) 0:=by
 have qa:AnalyticAt ℂ (mom ha 0) (Double.zeroO a):=(Hor.RN.Kernel.avgCLM.analyticAt _).comp (analyticAt_const.fun_mul (Double.local_fields ha (Double.complementary_unit h ha)).1)
 exact ((mLine h ha 0 ▸ qa)).comp (f:=minus h ha) (x:=0) (mA h ha)
lemma sA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (fun w=>src ha (minus h ha w)) 0:=
 ((mLine h ha 0 ▸ Double.sourceA ha (Double.complementary_unit h ha))).comp (f:=minus h ha) (x:=0) (mA h ha)
lemma ti{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (fun w:E=>1/(2*tau h ha w)) 0:=by
 exact analyticAt_const.fun_div (analyticAt_const.fun_mul (ta h ha)) (by change 2*tau h ha (0,0)≠0;rw[tLine];exact mul_ne_zero (by norm_num) (bnn h))
lemma fullA{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (F h ha) 0:=by
 have t:tau h ha 0≠0:=tLine h ha 0 ▸ bnn h
 exact (((yA a).fun_add (ti h ha)).fun_mul (((yA a).fun_mul (sA h ha)).fun_sub (m0A h ha))).fun_sub (((yA a).fun_mul (analyticAt_const.fun_sub (ta h ha))).fun_div (ta h ha) t)
lemma analytic_traces{a:ℝ}(h:0<a)(ha:a<3):AnalyticAt ℂ (AUV h ha) 0 ∧ AnalyticAt ℂ (AH h ha) 0:=by
 constructor
 · exact (((yA a).fun_add (ti h ha)).fun_mul ((sA h ha).fun_sub ((analyticAt_const.fun_mul (ta h ha)).fun_mul (m0A h ha)))).fun_sub ((analyticAt_const.fun_mul (yA a)).fun_mul (analyticAt_const.fun_sub (ta h ha)))
 · exact (((yA a).fun_sub (ti h ha)).neg).fun_mul (analyticAt_const.fun_sub (ta h ha))
end AdS4CFT3.Planar.Hydro.Charge
