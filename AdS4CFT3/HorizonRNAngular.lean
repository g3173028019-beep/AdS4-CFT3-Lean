import AdS4CFT3.HorizonRNTrace
import AdS4CFT3.HorizonRNSourceMap
/-! # Actual angular limits of the two charged boundary coefficients
t uniformizes the KI sheets, x=s-b(t). Results apply along arbitrary
complex nets with x/t→ξ, not just real or exactly straight rays. -/
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Angular
open Mode
def L0(a:ℝ):ℝ:= -(chi a)*Core.mode a 0+2*(chi a)*(∫u in (0:ℝ)..1,Core.mode a u)
def M0(a:ℝ):ℝ:= -(chi a)^2*Core.mode a 0
lemma mnon{a:ℝ}(ha:a<3):M0 a≠0:=by
 have c:0<chi a:=sub_pos.mpr ha;exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 c.ne')) (Core.mode_pos a 0).ne'
lemma avg_seed{a:ℝ}(ha:a<3):average (seed ha)=((∫u in (0:ℝ)..1,Core.mode a u:ℝ):ℂ):=by
 unfold Mode.average;rw[←intervalIntegral.integral_ofReal]
 apply intervalIntegral.integral_congr;intro v h
 have q:v∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using h
 simp[DC.lift,seed,DC.clip_val q]
theorem LM{a:ℝ}(ha:a<3):Tendsto (L ha) (𝓝 (star a)) (𝓝 (L0 a:ℂ)) ∧ Tendsto (M ha) (𝓝 (star a)) (𝓝 (M0 a:ℂ)):=by
 have k: Tendsto (fun p:Pm=>p.1) (𝓝 (star a)) (𝓝 (-(chi a:ℂ))):=continuous_fst.continuousAt.tendsto
 have c: Tendsto (fun p:Pm=>p.2.1) (𝓝 (star a)) (𝓝 (chi a:ℂ)):=(continuous_fst.comp continuous_snd).continuousAt.tendsto
 have l:=(k.mul (fld0_limit ha)).add ((c.const_mul (2:ℂ)).mul (avg_cont.continuousAt.tendsto.comp (rad_limit ha)))
 have m:=(k.mul (mom0_limit ha)).sub (c.mul (fld0_limit ha))
 constructor
 · rw[avg_seed] at l;unfold L L0;push_cast;exact l
 · have eq:=congrArg (fun t:ℝ=>(t:ℂ)) (Core.critical_flux a);push_cast at eq
   unfold M M0;push_cast;rw[←eq];exact m
def par(a:ℝ)(t x:ℂ):Pm:=(Cover.K a t,Cover.coef a t,Cover.b a t+x)
lemma cpos{a:ℝ}(ha:a<3):(chi a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'
lemma zeroK(a:ℝ):Cover.K a 0= -(chi a:ℂ):=by simp[Cover.K,chi]
lemma zeroc(a:ℝ):Cover.coef a 0=(chi a:ℂ):=by simp[Cover.coef,chi]
lemma zerob{a:ℝ}(ha:a<3):Cover.b a 0=κ a:=by rw[Cover.b,zeroK,zeroc];unfold κ;field_simp[cpos ha] <;> ring
lemma ccont(a:ℝ):Continuous (Cover.coef a):=by unfold Cover.coef;fun_prop
lemma kcont(a:ℝ):Continuous (Cover.K a):=by unfold Cover.K;fun_prop
lemma bcont{a:ℝ}(ha:a<3):ContinuousAt (Cover.b a) 0:=by
 have nz:2*Cover.coef (a:ℂ) 0≠0:=by rw[zeroc];exact mul_ne_zero (by norm_num) (cpos ha)
 exact ((kcont a).pow 2).continuousAt.div (continuous_const.mul (ccont a)).continuousAt nz
lemma path_limit{a:ℝ}(ha:a<3){ι:Type*}{F:Filter ι}{t x:ι→ℂ}
 (tt:Tendsto t F (𝓝 0))(xx:Tendsto x F (𝓝 0)):Tendsto (fun j=>par a (t j) (x j)) F (𝓝 (star a)):=by
 have k:=((kcont a).continuousAt (x:=0)).tendsto.comp tt
 have c:=((ccont a).continuousAt (x:=0)).tendsto.comp tt
 have b:=((bcont ha).tendsto.comp tt).add xx
 rw[zeroK] at k;rw[zeroc] at c;rw[zerob ha,add_zero] at b
 exact k.prodMk_nhds (c.prodMk_nhds b)
def numer{a:ℝ}(ha:a<3)(t x:ℂ):=A ha (par a t x) (Cover.b a t)
def grad{a:ℝ}(ha:a<3)(t x:ℂ):=B ha (par a t x) (Cover.b a t)
def src{a:ℝ}(ha:a<3)(t x:ℂ):=UV.source (Cover.b a t+x) (numer ha t x) (grad ha t x)
def response{a:ℝ}(ha:a<3)(t x:ℂ):=numer ha t x/src ha t x
def d0(a:ℝ):ℂ:=(chi a:ℂ)/(4*(a:ℂ))
def aa(a:ℝ)(v:ℂ):= -2*κ a*d0 a+v*(L0 a:ℂ)
def ss(a:ℝ)(v:ℂ):=v*(M0 a:ℂ)-κ a*aa a v
theorem scaled{a:ℝ}(h0:0<a)(ha:a<3){ι:Type*}{F:Filter ι}{t x:ι→ℂ}{v:ℂ}
 (tt:Tendsto t F (𝓝 0))(ne:∀ᶠj in F,t j≠0)(sl:Tendsto (fun j=>x j/t j) F (𝓝 v)):
 Tendsto (fun j=>numer ha (t j) (x j)/t j) F (𝓝 (aa a v)) ∧
 Tendsto (fun j=>grad ha (t j) (x j)/t j) F (𝓝 (v*(M0 a:ℂ))) ∧
 Tendsto (fun j=>src ha (t j) (x j)/t j) F (𝓝 (ss a v)):=by
 have an:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h0.ne'
 have xx:Tendsto x F (𝓝 0):=by
   have r:=sl.mul tt;rw[mul_zero] at r;exact r.congr' (ne.mono fun j h=>div_mul_cancel₀ _ h)
 have h:=path_limit ha tt xx
 have l:=(LM ha).1.comp h;have m:=(LM ha).2.comp h
 have f: Tendsto (fun j=>Cover.b a (t j)+x j) F (𝓝 (κ a)):=by simpa only [Function.comp_apply,zerob ha,add_zero] using ((bcont ha).tendsto.comp tt).add xx
 have c:Tendsto (fun j=>Cover.coef a (t j)) F (𝓝 (chi a:ℂ)):=by
   have e:=((ccont a).continuousAt (x:=0)).tendsto.comp tt;rw[zeroc] at e;exact e.congr (fun j=>rfl)
 have H:∀ᶠj in F,ok ha (par a (t j) (x j)) ∧ Cover.coef a (t j)≠0:= (h.eventually (neighborhood ha)).and (c.eventually_ne (cpos ha))
 have A:Tendsto (fun j=>numer ha (t j) (x j)/t j) F (𝓝 (aa a v)):=by
   have q:=((f.const_mul (-2:ℂ)).mul (c.div_const (4*(a:ℂ)))).add (sl.mul l)
   apply q.congr';filter_upwards [H,ne] with j hj tj
   have tr:=trace ha hj.1 (Cover.spectral an (t j) hj.2)
   have gap:=Cover.gap an (t j)
   change Cover.K a (t j)+Cover.coef a (t j)=_ at gap
   unfold numer;rw[tr.1];change (-2*(Cover.b a (t j)+x j))*(Cover.coef a (t j)/(4*(a:ℂ)))+(x j/t j)*L ha (par a (t j) (x j))=(-2*(Cover.b a (t j)+x j)*(Cover.K a (t j)+Cover.coef a (t j))+
      (Cover.b a (t j)+x j-Cover.b a (t j))*L ha (par a (t j) (x j)))/t j
   rw[gap];field_simp [tj,an];ring
 have B:Tendsto (fun j=>grad ha (t j) (x j)/t j) F (𝓝 (v*(M0 a:ℂ))):=by
   apply (sl.mul m).congr';filter_upwards [H,ne] with j hj tj
   have tr:=trace ha hj.1 (Cover.spectral an (t j) hj.2)
   unfold grad;rw[tr.2];change (x j/t j)*M ha (par a (t j) (x j))=(Cover.b a (t j)+x j-Cover.b a (t j))*M ha (par a (t j) (x j))/t j
   ring
 refine ⟨A,B,(B.sub (f.mul A)).congr ?_⟩;intro j;unfold src UV.source;ring
theorem angular_limit{a:ℝ}(h0:0<a)(ha:a<3){ι:Type*}{F:Filter ι}{t x:ι→ℂ}{v:ℂ}
 (tt:Tendsto t F (𝓝 0))(ne:∀ᶠj in F,t j≠0)(sl:Tendsto (fun j=>x j/t j) F (𝓝 v))(ns:ss a v≠0):
 Tendsto (fun j=>response ha (t j) (x j)) F (𝓝 (aa a v/ss a v)):=by
 obtain ⟨A,_,S⟩:=scaled h0 ha tt ne sl
 apply (A.div S ns).congr';filter_upwards [ne] with j tj
 exact div_div_div_cancel_right₀ tj _ _
end AdS4CFT3.Planar.Hor.RN.Angular
