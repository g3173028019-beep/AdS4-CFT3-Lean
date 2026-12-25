import AdS4CFT3.HorizonRNFixedSlice
import AdS4CFT3.HorizonRNPhysicalMetric
/-! # A finite pure metric entry in addition to the two unbounded ones
At fixed s=κ, division by t is removable in each eigenchannel; the reduced
Robin source h0 is strictly positive. Symmetric reconstruction of the two
analytic germs cancels the singular eigenprojector and yields a finite
density limit at the same physical chaos point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Fixed
open Mode Angular Skipping
def eta(t:ℂ):=((12/5:ℂ)+2*t-(5/12:ℂ)^2*t^3)/(2*co t)
lemma e0:eta 0=1/2:=by rw[eta,cform];norm_num
lemma oterm{t:ℂ}(cn:co t≠0):offset 0 t=t*eta t:=by
 unfold offset freq bv Cover.b;change κ a+0*t-kval t^2/(2*co t)=t*eta t
 calc _=(κ a*(2*co t)-kval t^2)/(2*co t):=by field_simp [cn];ring
      _=_:=by unfold eta;rw[←mul_div_assoc];congr 1;rw[Kform,cform,kE];norm_num [kr,chi,a];ring
lemma etaA:AnalyticAt ℂ eta 0:=by
 unfold eta;apply AnalyticAt.fun_div _ (analyticAt_const.fun_mul coA) (by rw[cform];norm_num)
 exact (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_sub (analyticAt_const.fun_mul (analyticAt_id.pow 3))
def nm(t:ℂ):= -2*κ a*(co t/(4*(a:ℂ)))+eta t*L ah (line t)
def ds(t:ℂ):=eta t*M ah (line t)-κ a*nm t
def rr(t:ℂ):=nm t/ds t
lemma nmA:AnalyticAt ℂ nm 0:=by unfold nm;exact (analyticAt_const.fun_mul (coA.fun_div analyticAt_const (by norm_num[a]))).fun_add (etaA.fun_mul LA)
lemma dsA:AnalyticAt ℂ ds 0:=by unfold ds;exact (etaA.fun_mul MA).fun_sub (analyticAt_const.fun_mul nmA)
lemma ds0:ds 0=(Exceptional.h0:ℂ):=by
 have c:co 0=(chi a:ℂ):=zeroc a
 have e:=ss_form 0;rw[add_zero,zero_mul,add_zero] at e
 rw[←e];unfold ds nm ss aa d0;rw[e0,c,values.1,values.2]
lemma rrA:AnalyticAt ℂ rr 0:=nmA.fun_div dsA (ds0 ▸ Complex.ofReal_ne_zero.mpr central_positive.ne')
lemma branch0(t:ℂ):par a t (offset 0 t)=line t:=by
 change (kval t,co t,bv t+offset 0 t)=(kval t,co t,κ a);rw[eqfreq];simp[freq]
lemma baway:∀ᶠt in 𝓝 (0:ℂ),co t≠0:=coA.continuousAt.tendsto.eventually_ne (by rw[cform];norm_num)
theorem removable:∀ᶠt in 𝓝[≠](0:ℂ),response ah t (offset 0 t)=rr t:=by
 filter_upwards [allowed.filter_mono nhdsWithin_le_nhds,baway.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with t hh cn ne
 have n:t≠0:=ne;have an:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
 have tr:=trace ah hh (Cover.spectral an t cn)
 have g:=Cover.gap an t
 change kval t+co t=t*co t/(4*(a:ℂ)) at g
 have A:numer ah t (offset 0 t)=t*nm t:=by
   unfold numer;rw[branch0,tr.1];unfold nm;change -2*κ a*(kval t+co t)+(κ a-bv t)*L ah (line t)=_
   have x:κ a-bv t=t*eta t:=by simpa only [offset,freq,zero_mul,add_zero] using oterm (t:=t) cn
   rw[g,x];ring
 have B:grad ah t (offset 0 t)=t*(eta t*M ah (line t)):=by
   unfold grad;rw[branch0,tr.2];change (κ a-bv t)*M ah (line t)=_
   have x:κ a-bv t=t*eta t:=by simpa [offset,freq] using oterm (t:=t) cn
   rw[x];ring
 have S:src ah t (offset 0 t)=t*ds t:=by
   rw[real_src];unfold UV.source;rw[A,B];unfold freq ds;ring
 unfold response rr;rw[A,S];exact mul_div_mul_left _ _ n
def weighted(t:ℂ):=co t*rr t
def finiteValue:ℂ:=-(chi a:ℂ)/6*deriv weighted 0
lemma weightedA:AnalyticAt ℂ weighted 0:=coA.fun_mul rrA
theorem finite_entry:Tendsto (fun r:ℝ=>edm 0 (T r)) punct (𝓝 finiteValue):=by
 have negT:Tendsto (fun r=> -T r) punct (𝓝 0):=by simpa only[neg_zero] using t_at.neg
 have n:=real_ne.mono (fun r h=>tne h)
 have pos:=(t0 t_at n).eventually removable
 have neg:=(t0 negT (n.mono fun r h=>neg_ne_zero.mpr h)).eventually removable
 have d:=weightedA.differentiableAt.hasDerivAt
 have dm:HasDerivAt (fun t:ℂ=>weighted t-weighted (-t)) (2*deriv weighted 0) 0:=by
   have n:HasDerivAt (fun t:ℂ=>weighted (-t)) (-deriv weighted 0) 0:=by
     have ds:HasDerivAt weighted (deriv weighted 0) (-(0:ℂ)):=by simpa only[neg_zero] using d
     exact (ds.comp 0 (hasDerivAt_id' (0:ℂ)).neg).congr_deriv (by ring)
   exact (d.fun_sub n).congr_deriv (by ring)
 have t:Tendsto (fun t:ℂ=>(weighted t-weighted (-t))/t) (𝓝[≠]0) (𝓝 (2*deriv weighted 0)):=by
   simpa only[zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using dm.tendsto_slope_zero
 have k:=((kcont a).continuousAt (x:=0)).tendsto.comp t_at;rw[zeroK] at k
 have e:=(k.div_const 12).mul (t.comp (t0 t_at n))
 have q:Tendsto (fun r=>kval (T r)/12*((weighted (T r)-weighted (-T r))/T r)) punct (𝓝 finiteValue):=by
   unfold finiteValue;convert e using 2 <;> first | rfl | ring
 apply q.congr';filter_upwards [pos,neg,n] with r hp hm hn
 unfold edm UV.metric;rw[cdiff];unfold response at hp hm
 rw[hp,show -(0:ℂ)=0 by norm_num,hm];unfold weighted;field_simp[hn];ring
end AdS4CFT3.Planar.Hor.RN.Exceptional.Fixed
