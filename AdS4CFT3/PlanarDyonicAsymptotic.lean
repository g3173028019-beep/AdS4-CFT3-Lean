import AdS4CFT3.PlanarDyonicOhm
/-! # Fixed magnetic field, finite-density dissipative response
No frequency derivatives and no exchange of a hydrodynamic expansion with a
horizon limit. The Gaussian world-volume coupling is factored out here. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
open scoped Topology
def Z(b w A:ℂ):=I*b+w*A
def N(c s w q:ℂ):=c^2*w^2+s^2*q^2
lemma fractions {c s w q:ℂ}(cs:c^2+s^2=1)(sw:s≠0)(ww:w≠0)(nn:N c s w q≠0):
    de c s (q/w)≠0 ∧ xx c s (q/w)=w*q/N c s w q ∧ xy c s (q/w)-c/s= -c*w^2/(s*N c s w q):=by
  have d:de c s (q/w)=N c s w q/w^2:=by unfold de N;field_simp [ww] <;> ring
  have nz:=div_ne_zero nn (pow_ne_zero 2 ww)
  refine ⟨d▸nz,?_,?_⟩
  · unfold xx;rw [d];field_simp [ww,nn] <;> ring
  · unfold xy;rw [d];field_simp [ww,sw,nn];unfold N
    linear_combination (norm:=ring) (-c*w^2)*cs
lemma canceled {c s b w A:ℂ}(sw:s≠0)(bw:b≠0)(ww:w≠0)(nn:N c s w (Z b w A)≠0):
    (w*Z b w A/N c s w (Z b w A)+I*w/(s^2*b))/w^2=
    I*(s^2*Z b w A*A+c^2*w)/(b*s^2*N c s w (Z b w A)):=by
  let q:=Z b w A
  let d:=N c s w q
  have dn:d≠0:=nn
  have k:b+I*q=I*w*A:=by dsimp [q,Z];linear_combination (norm:=ring) b*I_sq
  change (w*q/d+I*w/(s^2*b))/w^2=I*(s^2*q*A+c^2*w)/(b*s^2*d)
  calc _=(w*q*s^2*b+I*w*d)/(w^2*s^2*b*d):=by field_simp [ww,sw,bw,dn] <;> ring
       _=(I*w^2*(s^2*q*A+c^2*w))/(w^2*s^2*b*d):=by congr 1;dsimp [d,N];linear_combination (norm:=ring) (w*s^2*q)*k
       _=_:=by field_simp [ww,bw,sw,dn] <;> ring
def opt {a:ℝ}(ha:0≤a)(ht:a<3):ℝ→ℂ:=DC.optical ha ht 1
def zed{a:ℝ}(ha:0≤a)(ht:a<3)(w:ℝ):=Z (DC.b a) w (DC.absorb ha ht w)
def enn{a:ℝ}(ha:0≤a)(ht:a<3)(c s:ℂ)(w:ℝ):=N c s w (zed ha ht w)
lemma opt_ratio {a w:ℝ}(ha:0≤a)(ht:a<3)(nw:(w:ℂ)≠0):opt ha ht w=zed ha ht w/(w:ℂ):=by
  simp only [opt,DC.optical,Complex.ofReal_one,one_pow,inv_one,one_mul,zed,Z];field_simp [nw] <;> ring
lemma ibsq(b:ℂ):(I*b)^2= -b^2:=by linear_combination (norm:=ring) b^2*I_sq
lemma zlimit {a:ℝ}(ha:0≤a)(ht:a<3):Tendsto (zed ha ht) (𝓝 0) (𝓝 (I*(DC.b a:ℂ))):=by
  have w:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)):=by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
  unfold zed Z
  simpa only [zero_mul,add_zero] using (w.mul (DC.regular_limit ha ht)).const_add (I*(DC.b a:ℂ))
lemma nlimit {a:ℝ}(ha:0≤a)(ht:a<3)(c s:ℂ):Tendsto (enn ha ht c s) (𝓝 0) (𝓝 (-(s^2*(DC.b a:ℂ)^2))):=by
  have w:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)):=by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
  unfold enn N
  simpa only [zero_pow (by decide:2≠0),mul_zero,zero_add,ibsq,mul_neg] using ((w.pow 2).const_mul (c^2)).add (((zlimit ha ht).pow 2).const_mul (s^2))
lemma regular_inputs {a:ℝ}(ha:0<a)(ht:a<3){c s:ℂ}(cs:c^2+s^2=1)(sn:s≠0):
    ∀ᶠ w:ℝ in 𝓝[≠] 0, (w:ℂ)≠0 ∧ enn ha.le ht c s w≠0 ∧ de c s (opt ha.le ht w)≠0:=by
  have b:0<DC.b a:=by unfold DC.b;positivity
  have bc:(DC.b a:ℂ)≠0:=by exact_mod_cast b.ne'
  have d:-(s^2*(DC.b a:ℂ)^2)≠0:=neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 sn) (pow_ne_zero 2 bc))
  have ev:=((nlimit ha.le ht c s).eventually_ne d).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  filter_upwards [ev,self_mem_nhdsWithin] with w nd nw
  have wc:(w:ℂ)≠0:=by exact_mod_cast (show w≠0 from nw)
  exact ⟨wc,nd,by rw [opt_ratio ha.le ht wc];exact (fractions cs sn wc nd).1⟩
set_option maxHeartbeats 1800000 in
lemma quad_limit {c s b H:ℂ}(cs:c^2+s^2=1)(sn:s≠0)(bn:b≠0)(A:ℝ→ℂ)(hA:Tendsto A (𝓝 0) (𝓝 H)):
    let S:ℝ→ℂ:=fun t=>I*b/t+A t
    Tendsto (fun t:ℝ=>(xx c s (S t)+I*t/(s^2*b))/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 (H/(s^2*b^2))) ∧
    Tendsto (fun t:ℝ=>(xy c s (S t)-c/s)/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 (c/(s^3*b^2))) :=by
  dsimp only
  let q:ℝ→ℂ:=fun t=>Z b t (A t)
  let d:ℝ→ℂ:=fun t=>N c s t (q t)
  have nd:-(s^2*b^2)≠0:=neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 sn) (pow_ne_zero 2 bn))
  have w:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)):=by simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
  have z:Tendsto q (𝓝 0) (𝓝 (I*b)):=by dsimp [q,Z];simpa only [zero_mul,add_zero] using (w.mul hA).const_add (I*b)
  have dd:Tendsto d (𝓝 0) (𝓝 (-(s^2*b^2))):=by dsimp only [d,N];simpa only [zero_pow (by decide:2≠0),mul_zero,zero_add,ibsq,mul_neg] using ((w.pow 2).const_mul (c^2)).add ((z.pow 2).const_mul (s^2))
  have ev:∀ᶠ t:ℝ in 𝓝[≠] 0, (t:ℂ)≠0 ∧ d t≠0:=by
    filter_upwards [(dd.eventually_ne nd).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ)),self_mem_nhdsWithin] with t dt ti
    exact ⟨by exact_mod_cast (show t≠0 from ti),dt⟩
  have l:Tendsto (fun t:ℝ=>I*(s^2*q t*A t+c^2*(t:ℂ))/(b*s^2*d t)) (𝓝 0)
    (𝓝 (I*(s^2*(I*b)*H+c^2*0)/(b*s^2* -(s^2*b^2)))):=
      ((((z.const_mul (s^2)).mul hA).add (w.const_mul (c^2))).const_mul I).div (dd.const_mul (b*s^2)) (mul_ne_zero (mul_ne_zero bn (pow_ne_zero 2 sn)) nd)
  have e:I*(s^2*(I*b)*H+c^2*0)/(b*s^2* -(s^2*b^2))=H/(s^2*b^2):=by
    rw [show I*(s^2*(I*b)*H+c^2*0)= -s^2*b*H by linear_combination (norm:=ring) (s^2*b*H)*I_sq]
    field_simp [bn,sn] <;> ring
  rw [e] at l
  have r:Tendsto (fun t:ℝ=> -c/(s*d t)) (𝓝 0) (𝓝 (-c/(s*(-(s^2*b^2))))):=tendsto_const_nhds.div (dd.const_mul s) (mul_ne_zero sn nd)
  have er:-c/(s*(-(s^2*b^2)))=c/(s^3*b^2):=by field_simp [sn,bn] <;> ring
  rw [er] at r
  have sr(t:ℝ)(pos:(t:ℂ)≠0):I*b/t+A t=q t/t:=by dsimp [q,Z];field_simp [pos] <;> ring
  constructor
  · apply (l.mono_left nhdsWithin_le_nhds).congr';filter_upwards [ev] with t h
    change I*(s^2*q t*A t+c^2*(t:ℂ))/(b*s^2*d t)=_
    rw [sr t h.1,(fractions cs sn h.1 (show N c s (t:ℂ) (q t)≠0 from h.2)).2.1]
    exact (canceled sn bn h.1 (show N c s (t:ℂ) (Z b t (A t))≠0 from h.2)).symm
  · apply (r.mono_left nhdsWithin_le_nhds).congr';filter_upwards [ev] with t h
    change -c/(s*d t)=_
    rw [sr t h.1,(fractions cs sn h.1 (show N c s (t:ℂ) (q t)≠0 from h.2)).2.2]
    change -c/(s*d t)=(-c*(t:ℂ)^2/(s*d t))/(t:ℂ)^2
    field_simp [h.1,sn,h.2] <;> ring
/-- Finite complex quadratic corrections at fixed nonzero magnetic field. -/
theorem quadratic {a:ℝ}(ha:0<a)(ht:a<3){c s:ℂ}(cs:c^2+s^2=1)(sn:s≠0):
    Tendsto (fun w:ℝ=>(xx c s (opt ha.le ht w)+I*w/(s^2*(DC.b a:ℂ)))/(w:ℂ)^2) (𝓝[≠] 0)
      (𝓝 ((DC.h a:ℂ)^2/(s^2*(DC.b a:ℂ)^2))) ∧
    Tendsto (fun w:ℝ=>(xy c s (opt ha.le ht w)-c/s)/(w:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (c/(s^3*(DC.b a:ℂ)^2))) :=by
  have bp:0<DC.b a:=by unfold DC.b;positivity
  have bc:(DC.b a:ℂ)≠0:=by exact_mod_cast bp.ne'
  simpa only [opt,DC.optical,Complex.ofReal_one,one_pow,inv_one,one_mul] using quad_limit cs sn bc (DC.absorb ha.le ht) (DC.regular_limit ha.le ht)
end AdS4CFT3.Planar.Dyon
