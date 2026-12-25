import AdS4CFT3.HorizonRNEnergyBlowup
/-! # Every finite pure energy value on the physical critical charge
A one-parameter family with exactly the same imaginary momentum trajectory
K=−12/5−5ρ²/12, s=κ−λρ² realizes *every* complex limiting response with
unit metric and no electric source. This uses both entire ingoing profiles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Blow
open Mode Angular Skipping
def slope:ℂ:=(chi a:ℂ)*(2*κ a*d0 a*(M0 a:ℂ))/(Exceptional.h0:ℂ)^2
lemma sn:slope≠0:=by
 unfold slope
 have ch:=cpos ah;have k:κ a≠0:=by rw[kE];exact Complex.ofReal_ne_zero.mpr (krP ah).ne'
 have d:d0 a≠0:=by rw[dE,dr1];norm_num
 exact div_ne_zero (mul_ne_zero ch (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) k) d) (Complex.ofReal_ne_zero.mpr (mnon ah)))) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr central_positive.ne'))
lemma qvD:HasDerivAt (fun v:ℂ=>qr (0,v)) slope 0:=by
 have hx:HasDerivAt (fun v:ℂ=>aa a (1/2+v)) (L0 a:ℂ) 0:=by
   unfold aa;apply ((hasDerivAt_const (0:ℂ) (-2*κ a*d0 a)).fun_add (((hasDerivAt_id' (0:ℂ)).const_add (1/2:ℂ)).mul_const (L0 a:ℂ))).congr_deriv;ring
 have dy:HasDerivAt (fun v:ℂ=>(Exceptional.h0:ℂ)+v*(Exceptional.e0:ℂ)) (Exceptional.e0:ℂ) 0:=by
   apply ((hasDerivAt_const (0:ℂ) (Exceptional.h0:ℂ)).fun_add ((hasDerivAt_id' (0:ℂ)).mul_const (Exceptional.e0:ℂ))).congr_deriv;ring
 have nz:(Exceptional.h0:ℂ)≠0:=Complex.ofReal_ne_zero.mpr central_positive.ne'
 rw[show (fun v:ℂ=>qr (0,v))=(fun v=>(chi a:ℂ)*(aa a (1/2+v)/((Exceptional.h0:ℂ)+v*(Exceptional.e0:ℂ)))) from funext qv]
 apply ((hx.fun_div dy (by simpa using nz)).const_mul (chi a:ℂ)).congr_deriv
 simp only[zero_mul,add_zero];unfold slope aa;rw[dE,dr1,kE];unfold Exceptional.h0 Exceptional.e0;push_cast;ring
def D:E→L[ℂ]ℂ:=fderiv ℂ qr 0
lemma dAxes:D (1,0)=deriv Fixed.weighted 0 ∧ D (0,1)=slope:=by
 have f:=qrA.differentiableAt.hasFDerivAt
 have t:HasDerivAt (fun z:ℂ=>(z,(0:ℂ))) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
 have v:HasDerivAt (fun z:ℂ=>((0:ℂ),z)) (0,1) 0:=(hasDerivAt_const _ (0:ℂ)).prodMk (hasDerivAt_id' _)
 have A:=f.comp_hasDerivAt (f:=fun z:ℂ=>(z,(0:ℂ))) 0 t
 have B:=f.comp_hasDerivAt (f:=fun z:ℂ=>((0:ℂ),z)) 0 v
 refine ⟨?_,B.unique qvD⟩
 change HasDerivAt (fun z:ℂ=>qr (z,0)) (D (1,0)) 0 at A
 simp_rw[qfixed] at A;exact A.deriv.symm
def ray(l t:ℂ):E:=(t,l*t)
lemma ray0(l:ℂ):ray l 0=0:=by simp[ray]
lemma rayD(l:ℂ):HasDerivAt (ray l) (1,l) 0:=by
 apply ((hasDerivAt_id' (0:ℂ)).prodMk ((hasDerivAt_id' (0:ℂ)).const_mul l)).congr_deriv;simp
lemma deriv_ray(l:ℂ):HasDerivAt (fun t=>qr (ray l t)) (deriv Fixed.weighted 0+l*slope) 0:=by
 have d:HasFDerivAt qr D (ray l 0):=by rw[ray0];exact qrA.differentiableAt.hasFDerivAt
 apply (d.comp_hasDerivAt (f:=ray l) 0 (rayD l)).congr_deriv
 have e:((1,l):E)=(1,0)+l • ((0,1):E):=by apply Prod.ext <;> simp
 rw[e,map_add,map_smul,dAxes.1,dAxes.2];rfl
lemma odd_slope{f:ℂ→ℂ}{c:ℂ}(h:HasDerivAt f c 0):Tendsto (fun t:ℂ=>(f t-f (-t))/t) (𝓝[≠]0) (𝓝 (2*c)):=by
 have n:HasDerivAt (fun t:ℂ=>f (-t)) (-c) 0:=by
   have d:HasDerivAt f c (-(0:ℂ)):=by simpa only[neg_zero] using h
   exact (d.comp 0 (hasDerivAt_id' (0:ℂ)).neg).congr_deriv (by ring)
 have v:HasDerivAt (fun t:ℂ=>f t-f (-t)) (2*c) 0:=(h.fun_sub n).congr_deriv (by ring)
 simpa only[zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using v.tendsto_slope_zero
def value(l:ℂ):=Fixed.finiteValue-(chi a:ℂ)/6*l*slope
lemma chart{F:Filter ℂ}{t:ℂ→ℂ}(l:ℂ)(tt:Tendsto t F (𝓝 0))(nz:∀ᶠj in F,t j≠0):
 ∀ᶠj in F,co (t j)*response ah (t j) (offset (l*t j) (t j))=qr (ray l (t j)) ∧
 src ah (t j) (offset (l*t j) (t j))≠0:=by
 have v:=(rayD l).continuousAt.tendsto.comp tt;rw[ray0] at v
 filter_upwards[v.eventually selected,nz] with j h n using h n
lemma actual(l:ℂ):∀ᶠt in 𝓝[≠](0:ℂ),
 edm (l*t) t=kval t/12*((qr (ray l t)-qr (ray l (-t)))/t) ∧
 src ah t (offset (l*t) t)≠0 ∧ src ah (-t) (offset (-(l*t)) (-t))≠0:=by
 have n:∀ᶠt:ℂ in 𝓝[≠]0,t≠0:=self_mem_nhdsWithin
 have tt:Tendsto (fun t:ℂ=>t) (𝓝[≠]0) (𝓝 (0:ℂ)):=tendsto_id.mono_left nhdsWithin_le_nhds
 have nt:Tendsto (fun t:ℂ=> -t) (𝓝[≠]0) (𝓝 (0:ℂ)):=by simpa only[neg_zero] using tt.neg
 filter_upwards[chart l tt n,chart l nt (n.mono fun t h=>neg_ne_zero.mpr h),n] with t p q ns
 rw[mul_neg] at q
 refine ⟨?_,p.2,q.2⟩
 unfold edm UV.metric;rw[cdiff,←p.1,←q.1];unfold response;field_simp[ns];ring
theorem parabolic_limit(l:ℂ):Tendsto (fun r:ℝ=>edm (l*T r) (T r)) punct (𝓝 (value l)):=by
 have n:=real_ne.mono (fun r h=>tne h);have t:=t0 t_at n
 have k:=((kcont a).continuousAt (x:=0)).tendsto.comp t_at;rw[zeroK] at k
 have e:=(k.div_const 12).mul ((odd_slope (deriv_ray l)).comp t)
 have q:Tendsto (fun r:ℝ=>kval (T r)/12*((qr (ray l (T r))-qr (ray l (-(T r))))/T r)) punct (𝓝 (value l)):=by
   unfold value Fixed.finiteValue;convert e using 2 <;> first | rfl | ring
 exact q.congr' ((t.eventually (actual l)).mono fun r h=>h.1.symm)
theorem every_pure_energy(g:ℂ):∃l:ℂ,Tendsto (fun r:ℝ=>edm (l*T r) (T r)) punct (𝓝 g) ∧
 (∀ᶠr in punct,src ah (T r) (offset (l*T r) (T r))≠0 ∧ src ah (-(T r)) (offset (-(l*T r)) (-(T r)))≠0):=by
 let l:ℂ:=(Fixed.finiteValue-g)*6/((chi a:ℂ)*slope)
 have e:value l=g:=by unfold value l;field_simp[cpos ah,sn];ring
 refine ⟨l,e ▸ parabolic_limit l,?_⟩
 exact ((t0 t_at (real_ne.mono fun r h=>tne h)).eventually (actual l)).mono fun _ h=>h.2
theorem physical_frequency(l:ℂ)(r:ℝ):freq (l*T r) (T r)=κ a-l*(r:ℂ)^2:=by unfold freq;rw[show l*T r*T r=l*T r^2 by ring,t_sq];ring
lemma data_of_nz{v t ν:ℂ}(nt:t≠0)(nk:kval t≠0)(hn:ν≠0)
 (p:src ah t (offset v t)≠0)(q:src ah (-t) (offset (-v) (-t))≠0)(ht:ℂ):Data v t ν ht:=by
 have d:co t≠co (-t):=sub_ne_zero.mp (cdiff t ▸ (mul_ne_zero (by norm_num) nt))
 have s1:=real_src v t;have s2:=real_src (-v) (-t);rw[freqmates] at s2
 have p1:=s1 ▸ p;have p2:=s2 ▸ q
 unfold Data edm;rw[s1,s2];exact UV.pure_exists (K:=kval t) nk hn d p1 p2 a 1 ht
theorem physical_any(g ν:ℂ)(hn:ν≠0):∃l:ℂ,Tendsto (fun r:ℝ=>edm (l*T r) (T r)) punct (𝓝 g) ∧
 ∀ᶠr in punct,∀ht:ℂ,Data (l*T r) (T r) ν ht:=by
 obtain ⟨l,q,e⟩:=every_pure_energy g
 have k:=((kcont a).continuousAt (x:=0)).tendsto.comp t_at;rw[zeroK] at k
 refine ⟨l,q,?_⟩
 filter_upwards[e,real_ne,k.eventually_ne (neg_ne_zero.mpr (cpos ah))] with r sr nr nk ht
 exact data_of_nz (tne nr) nk hn sr.1 sr.2 ht
end AdS4CFT3.Planar.Hor.RN.Exceptional.Blow

