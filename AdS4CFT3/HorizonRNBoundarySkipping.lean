import AdS4CFT3.HorizonRNAngular
import AdS4CFT3.HorizonRNRegular
/-! # Boundary pole-skipping in the RN gravitational--electric eigenresponse
For every 0<Q²<3 there are two fully propagated regular rays with distinct
finite Robin boundary responses. On the chosen imaginary uniformizer the
KI denominator has *strictly negative* real part throughout the entire bulk,
even at the exceptional eigenvalue collision. The physical source rows are
those of the EJL interface; the mixed response need not equal pure energy. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Skipping
open Mode Angular
def kr(a:ℝ):=chi a/2
def dr(a:ℝ):=chi a/(4*a)
lemma kE(a:ℝ):κ a=(kr a:ℂ):=by unfold κ kr;push_cast;rfl
lemma dE(a:ℝ):d0 a=(dr a:ℂ):=by unfold d0 dr;push_cast;rfl
lemma krP{a:ℝ}(ha:a<3):0<kr a:=div_pos (sub_pos.mpr ha) (by norm_num)
lemma drP{a:ℝ}(h0:0<a)(ha:a<3):0<dr a:=div_pos (sub_pos.mpr ha) (by positivity)
def T(r:ℝ):ℂ:=(r:ℂ)*Complex.I
lemma tne{r:ℝ}(hr:r≠0):T r≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
lemma t_sq(r:ℝ):T r^2= -(r:ℂ)^2:=by unfold T;rw[mul_pow,Complex.I_sq];ring
lemma tre(r:ℝ):(T r).re=0:=by simp[T]
/-- Both sides of the double spectral cover avoid all interior KI poles. -/
theorem no_radial_pole{a r u:ℝ}(h0:0<a)(ha:a<3)(hr:r≠0)(hu:u∈Icc (0:ℝ) 1):
 d (Cover.K a (T r)) (Cover.coef a (T r)) (u:ℂ)≠0:=by
 have f:(d (Cover.K a (T r)) (Cover.coef a (T r)) (u:ℂ)).re=
   -(chi a)*(1-u)-r^2/(4*a):=by
   have e:Cover.K a (T r)=((-(chi a)-r^2/(4*a):ℝ):ℂ)+(((3-5*a)*r/(4*a):ℝ):ℂ)*I:=by
     unfold Cover.K;rw[t_sq];unfold T chi;push_cast;ring
   have q:Cover.coef a (T r)=(chi a:ℂ)+(r:ℂ)*I:=by unfold Cover.coef T chi;push_cast;rfl
   unfold d;rw[e,q];simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add];ring
 intro e;rw[e,Complex.zero_re] at f
 have c:0<chi a:=sub_pos.mpr ha
 have v:=div_pos (sq_pos_of_ne_zero hr) (show 0<4*a by positivity)
 linarith [mul_nonneg c.le (sub_nonneg.mpr hu.2)]
lemma ss0{a:ℝ}(h0:0<a)(ha:a<3):ss a 0≠0:=by
 have k:κ a≠0:=by rw[kE];exact Complex.ofReal_ne_zero.mpr (krP ha).ne'
 have d:d0 a≠0:=by rw[dE];exact Complex.ofReal_ne_zero.mpr (drP h0 ha).ne'
 simp [ss,aa,k,d]
lemma ssI{a:ℝ}(h0:0<a)(ha:a<3):ss a I≠0:=by
 have f:(ss a I).re=2*(kr a)^2*dr a:=by unfold ss aa;rw[kE,dE];simp[Complex.mul_re,Complex.sub_re];ring
 intro e;rw[e,Complex.zero_re] at f
 have:=mul_pos (mul_pos (by norm_num:0<(2:ℝ)) (sq_pos_of_pos (krP ha))) (drP h0 ha);linarith
theorem mobius(a:ℝ)(u v:ℂ):aa a u*ss a v-aa a v*ss a u=2*κ a*d0 a*(M0 a:ℂ)*(u-v):=by unfold ss aa;ring
theorem distinct{a:ℝ}(h0:0<a)(ha:a<3):aa a 0/ss a 0≠aa a I/ss a I:=by
 intro e;have z:=(div_eq_div_iff (ss0 h0 ha) (ssI h0 ha)).mp e
 have h:=mobius a 0 I
 rw[z,sub_self,kE,dE] at h
 have nz:2*(kr a:ℂ)*(dr a:ℂ)*(M0 a:ℂ)*(0-I)≠0:=by
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (krP ha).ne')) (Complex.ofReal_ne_zero.mpr (drP h0 ha).ne')) (Complex.ofReal_ne_zero.mpr (mnon ha))) (by simp)
 exact nz h.symm
def punct:=𝓝[≠](0:ℝ)
lemma real_ne:∀ᶠr in punct,r≠0:=self_mem_nhdsWithin
lemma t_at:Tendsto T punct (𝓝 0):=by
 have c:Continuous T:=by unfold T;fun_prop
 simpa [T,punct] using (c.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))
lemma lin(v:ℂ):Tendsto (fun r:ℝ=>v*T r/T r) punct (𝓝 v):=
 tendsto_const_nhds.congr' (real_ne.mono fun r hr=>(mul_div_cancel_right₀ v (tne hr)).symm)
theorem two_retarded_limits{a:ℝ}(h0:0<a)(ha:a<3):
 Tendsto (fun r=>response ha (T r) (0*T r)) punct (𝓝 (aa a 0/ss a 0)) ∧
 Tendsto (fun r=>response ha (T r) (I*T r)) punct (𝓝 (aa a I/ss a I)) ∧
 aa a 0/ss a 0≠aa a I/ss a I:=
 ⟨angular_limit h0 ha t_at (real_ne.mono fun _ h=>tne h) (lin 0) (ss0 h0 ha),
  angular_limit h0 ha t_at (real_ne.mono fun _ h=>tne h) (lin I) (ssI h0 ha),distinct h0 ha⟩
theorem incoming_selected{a:ℝ}(h0:0<a)(ha:a<3)(v:ℂ):∀ᶠr in punct,
 let t:=T r;let p:=par a t (v*t);let b:=Cover.b a t
 Radial.Wave a p.1 p.2.1 b p.2.2 (w ha p b) (wp ha p b) (wpp ha p b) ∧
 Radial.regular (w ha p b) (wp ha p b) ∧
 ∀Y P Z:ℝ→ℂ,Radial.Wave a p.1 p.2.1 b p.2.2 Y P Z→Radial.regular Y P→
 Y 0*src ha t (v*t)=numer ha t (v*t)*(P 0-p.2.2*Y 0):=by
 have xx:Tendsto (fun r=>v*T r) punct (𝓝 0):=by simpa using t_at.const_mul v
 have h:=(path_limit ha t_at xx).eventually (neighborhood ha)
 have c:Tendsto (fun r=>Cover.coef a (T r)) punct (𝓝 (chi a:ℂ)):=by
   have e:=((ccont a).continuousAt (x:=0)).tendsto.comp t_at;rw[zeroc] at e;exact e.congr (fun j=>rfl)
 filter_upwards [h,c.eventually_ne (cpos ha),real_ne] with r hr hc nz
 dsimp only
 have sc:=Cover.spectral (Complex.ofReal_ne_zero.mpr h0.ne') (T r) hc
 have eq:=Mode.equation ha hr sc;have reg:=Mode.regular ha hr (Cover.b a (T r))
 exact ⟨eq,reg,fun Y P Z e b=>Radial.uv_projective ha hr.1 e eq b reg (fun u hu=>no_radial_pole h0 ha nz hu)⟩
end AdS4CFT3.Planar.Hor.RN.Skipping
