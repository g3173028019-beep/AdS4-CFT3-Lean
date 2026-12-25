import AdS4CFT3.HorizonRNBoundarySkipping
import AdS4CFT3.HorizonRNMetricSource
/-! # Resolution of the charged sound branch collision at α=3/5
Both ingoing eigenmodes at the same *physical* (K,s) are controlled by the
same explicit seed. Their relative unwinding produces a genuine pure metric
density divergence, not just the singular eigenprojector itself. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional
open Mode Angular Skipping
def a:ℝ:=3/5
lemma ap:0<a:=by norm_num[a]
lemma ah:a<3:=by norm_num[a]
def kval(t:ℂ):=Cover.K a t
def co(t:ℂ):=Cover.coef a t
def bv(t:ℂ):=Cover.b a t
lemma Kform(t:ℂ):kval t= -(12/5:ℂ)+(5/12:ℂ)*t^2:=by unfold kval Cover.K a;push_cast;ring
lemma cform(t:ℂ):co t=12/5+t:=by unfold co Cover.coef a;push_cast;ring
lemma Kneg(t:ℂ):kval (-t)=kval t:=by rw[Kform,Kform];ring
lemma cdiff(t:ℂ):co t-co (-t)=2*t:=by rw[cform,cform];ring
lemma bd:HasDerivAt bv (-1/2) 0:=by
 have k:HasDerivAt kval 0 0:=by
   have eq:kval=fun t=> -(12/5:ℂ)+(5/12:ℂ)*t^2:=funext Kform
   rw[eq];apply ((hasDerivAt_const (0:ℂ) (-(12/5:ℂ))).fun_add ((hasDerivAt_pow 2 (0:ℂ)).const_mul (5/12:ℂ))).congr_deriv;norm_num
 have c:HasDerivAt co 1 0:=by
   have eq:co=fun t=>12/5+t:=funext cform
   rw[eq];apply ((hasDerivAt_const (0:ℂ) (12/5:ℂ)).fun_add (hasDerivAt_id' (0:ℂ))).congr_deriv;ring
 apply ((k.fun_pow 2).fun_div (c.const_mul 2) (by rw[cform];norm_num)).congr_deriv
 rw[Kform,cform];norm_num
def freq(v t:ℂ):=κ a+v*t
def offset(v t:ℂ):=freq v t-bv t
lemma offset0(v:ℂ):offset v 0=0:=by simp [offset,freq,bv,zerob ah]
lemma offset_slope(v:ℂ):Tendsto (fun t:ℂ=>offset v t/t) (𝓝[≠]0) (𝓝 (1/2+v)):=by
 have xy:HasDerivAt (offset v) (1/2+v) 0:=by
   apply (((hasDerivAt_const (0:ℂ) (κ a)).fun_add ((hasDerivAt_id' (0:ℂ)).const_mul v)).fun_sub bd).congr_deriv;ring
 have e:=xy.tendsto_slope_zero
 simpa only [zero_add,offset0,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using e
lemma eqfreq(v t:ℂ):bv t+offset v t=freq v t:=by unfold offset;ring
lemma freqmates(v t:ℂ):freq (-v) (-t)=freq v t:=by unfold freq;ring
def fval(v:ℂ):=aa a (1/2+v)/ss a (1/2+v)
def edm(v t:ℂ):=UV.metric (kval t) (co t) (co (-t)) 1 (numer ah t (offset v t)) (src ah t (offset v t))
   (numer ah (-t) (offset (-v) (-t))) (src ah (-t) (offset (-v) (-t)))
def residue(v:ℂ):=(-(chi a:ℂ)^2/12)*(fval v-fval (-v))
lemma t0{ι:Type*}{F:Filter ι}{t:ι→ℂ}(tt:Tendsto t F (𝓝 0))(ne:∀ᶠj in F,t j≠0):Tendsto t F (𝓝[≠]0):=tendsto_nhdsWithin_iff.mpr ⟨tt,ne⟩
theorem metric_residue{ι:Type*}{F:Filter ι}{t:ι→ℂ}(tt:Tendsto t F (𝓝 0))(ne:∀ᶠj in F,t j≠0)(v:ℂ)(sp:ss a (1/2+v)≠0)(sm:ss a (1/2+ -v)≠0):
 Tendsto (fun j=>t j*edm v (t j)) F (𝓝 (residue v)):=by
 have neg:Tendsto (fun j=> -t j) F (𝓝 0):=by simpa only [neg_zero] using tt.neg
 have nn:∀ᶠj in F,-t j≠0:=ne.mono fun _ h=>neg_ne_zero.mpr h
 have sp':=angular_limit ap ah tt ne ((offset_slope v).comp (t0 tt ne)) sp
 have sm':=angular_limit ap ah neg nn ((offset_slope (-v)).comp (t0 neg nn)) sm
 have k:=((kcont a).continuousAt (x:=0)).tendsto.comp tt
 have c:=((ccont a).continuousAt (x:=0)).tendsto.comp tt
 have e:=((ccont a).continuousAt (x:=0)).tendsto.comp neg
 rw[zeroK] at k;rw[zeroc] at c e
 have z:=((k.div_const (12:ℂ)).mul ((c.mul sp').sub (e.mul sm')))
 have z':Tendsto (fun j=>kval (t j)/12*(co (t j)*response ah (t j) (offset v (t j))-co (-t j)*response ah (-t j) (offset (-v) (-t j)))) F (𝓝 (residue v)):=by
   unfold residue fval
   convert z using 2 <;> first | rfl | ring
 apply z'.congr';filter_upwards [ne] with j h
 unfold edm UV.metric response;rw[cdiff];field_simp[h];ring
end AdS4CFT3.Planar.Hor.RN.Exceptional
