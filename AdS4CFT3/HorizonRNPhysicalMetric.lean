import AdS4CFT3.HorizonRNExceptional
/-! # Simultaneous physical metric sourcing of both regular RN eigenchannels
The common physical momentum/frequency and the two independent Robin source
rows are checked, both incoming amplitudes and the induced electric momentum
are constructed. Here h=1, z_a=0, h_yy=0 and h_tt may be −1/K. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional
open Mode Angular Skipping
def Data(v t ν ht:ℂ):Prop:=∃R J j:ℂ,
 UV.EJL a (kval t) (co t) ν 1 0 (edm v t) j 0 ht
   (numer ah t (offset v t)) (grad ah t (offset v t)) (freq v t) R ∧
 UV.EJL a (kval t) (co (-t)) ν 1 0 (edm v t) j 0 ht
   (numer ah (-t) (offset (-v) (-t))) (grad ah (-t) (offset (-v) (-t))) (freq v t) J
lemma real_src(v t:ℂ):src ah t (offset v t)=UV.source (freq v t) (numer ah t (offset v t)) (grad ah t (offset v t)):=by
 unfold src;rw[show Cover.b a t+offset v t=freq v t from eqfreq v t]
theorem physical_metric{ι:Type*}{F:Filter ι}{t:ι→ℂ}(tt:Tendsto t F (𝓝 0))(ne:∀ᶠj in F,t j≠0)(v:ℂ)(sp:ss a (1/2+v)≠0)(sm:ss a (1/2+ -v)≠0)(ν:ℂ)(hn:ν≠0):
 ∀ᶠj in F,∀ht:ℂ,Data v (t j) ν ht:=by
 have neg:Tendsto (fun j=> -t j) F (𝓝 0):=by simpa only [neg_zero] using tt.neg
 have nn:∀ᶠj in F,-t j≠0:=ne.mono fun _ h=>neg_ne_zero.mpr h
 have A:=(scaled ap ah tt ne ((offset_slope v).comp (t0 tt ne))).2.2.eventually_ne sp
 have B:=(scaled ap ah neg nn ((offset_slope (-v)).comp (t0 neg nn))).2.2.eventually_ne sm
 have K:=((kcont a).continuousAt (x:=0)).tendsto.comp tt;rw[zeroK] at K
 filter_upwards [ne,A,B,K.eventually_ne (neg_ne_zero.mpr (cpos ah))] with j tj p q nk
 let T:=t j;let z:=offset v T;let w:=offset (-v) (-T)
 have h1:src ah T z≠0:=fun e=>p (by change src ah T z/T=0;rw[e,zero_div])
 have h2:src ah (-T) w≠0:=fun e=>q (by change src ah (-T) w/(-T)=0;rw[e,zero_div])
 have d:co T≠co (-T):=sub_ne_zero.mp (cdiff T ▸ (mul_ne_zero (by norm_num) tj))
 have s1:=real_src v T;have s2:=real_src (-v) (-T);rw[freqmates] at s2
 have p1:UV.source (freq v T) (numer ah T z) (grad ah T z)≠0:=s1 ▸ h1
 have p2:UV.source (freq v T) (numer ah (-T) w) (grad ah (-T) w)≠0:=s2 ▸ h2
 intro ht;unfold Data edm;rw[s1,s2]
 exact UV.pure_exists (K:=kval T) nk hn d p1 p2 a 1 ht
end AdS4CFT3.Planar.Hor.RN.Exceptional
