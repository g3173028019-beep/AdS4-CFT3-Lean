import AdS4CFT3.HydroMovingSlope
import AdS4CFT3.HydroDiffusiveResponse
import AdS4CFT3.HydroChargeIsolatedArcs
/-! # Uniform cancellation of the apparent extra finite-frequency pole
The only physical singularity on the diffusion scaling line is y=−D.
At the positive Darboux direction direct substitution would give 0/0 in both
scaled UV data. A genuine two-point strict derivative controls their moving
zero, even when its displacement is of a different order from momentum. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 655000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Sound Charge Variation
open Charge.Iso (pp mm special fake)
def HX{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=Charge.Iso.H h ha (dif (special a) x) (special a)
def quotient{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=HX h ha x/(special a-fake h ha x)
lemma offset{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝[≠](0:ℂ),special a≠fake h ha x:=by
 have cn0:c0 a+(tt h ha 0)≠0:=by rw[tzero,add_zero];exact cn h
 have bt:(DC.b a:ℂ)=4*(a:ℂ)/c0 a:=by unfold DC.b c0;push_cast;rfl
 have ua:special a=c0 a/(8*(a:ℂ)):=by unfold special;rw[bt];field_simp[cn h,Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
 have ca:ContinuousAt (fun x:ℂ=>c0 a+tt h ha x) 0:=continuousAt_const.add (tA h ha).continuousAt
 filter_upwards[(tvE h ha).filter_mono nhdsWithin_le_nhds,(ca.tendsto.eventually_ne cn0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x te c nx
 have xn:x≠0:=nx
 have tn:tc h ha x≠0:=div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h.ne')) c
 have fe:fake h ha x=(c0 a+tt h ha x)/(8*(a:ℂ)):=by unfold fake tc;field_simp[Complex.ofReal_ne_zero.mpr h.ne',c] <;> ring
 rw[ua,fe];intro e;have n:tt h ha x≠0:=te ▸ mul_ne_zero xn tn
 apply n;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] at e;linear_combination (norm:=ring) -e
lemma divided{a:ℝ}(h:0<a)(ha:a<3):Tendsto (quotient h ha) (𝓝[≠]0) (𝓝 (special a+(dc a:ℂ))):=by
 let u:=special a;let b:=fake h ha;let F:=Graph.form (Charge.Iso.H h ha) u
 have bt:Tendsto (fun x=>b x-u) (𝓝[≠](0:ℂ)) (𝓝 0):=by simpa only[b,u,sub_self] using ((Charge.Iso.fakeT h ha).sub_const (special a)).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℂ)))
 have ne:∀ᶠx in 𝓝[≠](0:ℂ),(0:ℂ)≠b x-u:=(offset h ha).mono (fun x n e=>n (sub_eq_zero.mp e.symm).symm)
 have t:Tendsto (fun x:ℂ=>x) (𝓝[≠]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have f:=Graph.moving_slope (f:=F) (Charge.Iso.chartA h ha u) t (tendsto_const_nhds (x:=(0:ℂ))) bt ne
 have gr:IFT.B F=u+(dc a:ℂ):=by unfold F;rw[Charge.Iso.grad];unfold u;ring
 rw[gr] at f;apply f.congr'
 filter_upwards[(Charge.Iso.fake_root h ha).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x z nn
 have fo:F (x,0)=HX h ha x:=by unfold F Graph.form Graph.line HX dif;dsimp only;rw[add_zero]
 have fb:F (x,b x-u)=0:=by unfold F Graph.form Graph.line;dsimp only;rw[add_sub_cancel];exact z nn
 change (F (x,0)-F (x,b x-u))/(0-(b x-u))=HX h ha x/(u-b x);rw[fo,fb,sub_zero];ring
lemma ratio_alg(y t S M:ℂ)(tn:t≠0):
 uvHat y t S M=2*t*resolved y t S M-2*t*(y-1/(2*t))*(y+1/(2*t))*S:=by unfold uvHat resolved;field_simp[tn] <;> ring
lemma special_mode{a:ℝ}(h:0<a)(ha:a<3):let u:=special a
 Tendsto (fun x:ℂ=>mode ha (mm h ha (dif u x))) (𝓝[≠]0) (𝓝 (-(DC.h a:ℂ)^2/(u+(dc a:ℂ)))) ∧
 ∀ᶠx in 𝓝[≠](0:ℂ),ev ha (mm h ha (dif u x))≠0:=by
 let u:=special a;have sep:u+(dc a:ℂ)≠0:=by rw[add_comm];exact Charge.Iso.separation h
 have t:=difT u;have q:=divided h ha
 have te:∀ᶠx in 𝓝[≠](0:ℂ),let w:=dif u x;let m:=mm h ha w
 ev ha m≠0 ∧ mode ha m=2*tau h ha w-2*tau h ha w*(u+fake h ha x)/quotient h ha x:=by
   filter_upwards[dif_traces h ha u,(t.eventually (Charge.Iso.realparams h ha)).filter_mono nhdsWithin_le_nhds,
    (t.eventually (Charge.Iso.mode_source h ha)).filter_mono nhdsWithin_le_nhds,q.eventually_ne sep,offset h ha,
    self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x tr par src qn fn nx
   have xn:x≠0:=nx;let w:=dif u x;let m:=mm h ha w;let τ:=tau h ha w
   have qh:HX h ha x≠0:=by intro e;apply qn;unfold quotient;rw[e,zero_div]
   have factor:ev ha m=x^2*Charge.Iso.ss h ha w*HX h ha x:=by
     have z:=src xn;have sl:(dif u x).2/(dif u x).1=u:=by change x*u/x=u;field_simp[xn]
     rw[sl] at z;exact z
   have sn:Charge.Iso.ss h ha w≠0:=par.2.2.2.1;have tn:τ≠0:=par.2.2.1
   have n:ev ha m≠0:=factor ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero 2 xn) sn) qh
   have f:resolved u τ (Charge.Iso.ss h ha w) (Charge.Iso.M h ha w)=Charge.Iso.ss h ha w*HX h ha x:=by
     apply mul_left_cancel₀ (pow_ne_zero 2 xn);exact tr.2.2.1.symm.trans (factor.trans (mul_assoc _ _ _))
   have a:1/(2*τ)=fake h ha x:=rfl
   refine ⟨n,?_⟩;unfold mode;rw[tr.2.2.2,factor];change x^2*uvHat u τ (Charge.Iso.ss h ha w) (Charge.Iso.M h ha w)/_=_
   rw[ratio_alg _ _ _ _ tn,f,a];change _=2*τ-2*τ*(u+fake h ha x)/(HX h ha x/(u-fake h ha x))
   field_simp[xn,sn,qh,sub_ne_zero.mpr fn] <;> ring
 have b:=((data h ha).2.2.2.2.2.comp t).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℂ)))
 have fx:=(Charge.Iso.fakeT h ha).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℂ)))
 have l:=(b.const_mul 2).sub ((((b.const_mul 2).mul (fx.const_add u))).div q sep)
 have v:2*(DC.b a:ℂ)-2*(DC.b a:ℂ)*(u+u)/(u+(dc a:ℂ))= -(DC.h a:ℂ)^2/(u+(dc a:ℂ)):=by
   field_simp[sep];unfold u special dc;rw[hb h];push_cast;field_simp[bnn h] <;> ring
 change Tendsto _ _ (𝓝 (2*(DC.b a:ℂ)-2*(DC.b a:ℂ)*(u+u)/(u+(dc a:ℂ)))) at l
 rw[v] at l;exact ⟨l.congr' (te.mono (fun _ r=>r.2.symm)),te.mono (fun _ r=>r.1)⟩
theorem all_diffusive_frequencies{a:ℝ}(h:0<a)(ha:a<3){y ν:ℂ}(yn:y+(dc a:ℂ)≠0)(nn:ν≠0)(v:E):
 Tendsto (fun x:ℂ=>drive ha ν (pp h ha (dif y x)) v) (𝓝[≠]0) (𝓝 (shape a ν v 2 (-(DC.h a:ℂ)^2/(y+(dc a:ℂ))))) ∧
 ∀ᶠx in 𝓝[≠](0:ℂ),let p:=pp h ha (dif y x);let m:=mm h ha (dif y x)
 physicalRows ha ν p v (drive ha ν p v) (amp ha ν p v) (amp ha ν m v):=by
 by_cases en:y=special a
 · subst y;let u:=special a
   have un:u≠0:=div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (bnn h))
   obtain ⟨m,mn⟩:=special_mode h ha
   have p:=(dif_data h ha u).1
   have d:=(continuous_fst.tendsto _).comp p;have n:=(continuous_snd.tendsto _).comp p
   have val: -c0 a*u/(u/2)= -c0 a*2:=by field_simp[un]
   have pt:=n.div d (div_ne_zero un (by norm_num));dsimp only at pt;rw[val] at pt
   have eq:∀ᶠx in 𝓝[≠](0:ℂ),let w:=dif u x;let P:=posTr u (zP h ha w);let p:=pp h ha w
    ev ha p≠0 ∧ x*mode ha p=P.2/P.1:=by
     filter_upwards[dif_traces h ha u,(d.eventually_ne (div_ne_zero un (by norm_num))).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x r n0 nx
     have xn:x≠0:=nx;refine ⟨r.1 ▸ mul_ne_zero (pow_ne_zero 2 xn) n0,?_⟩;unfold mode;rw[r.2.1,r.1];field_simp[xn,n0]
   constructor
   · rw[←freeze h nn];exact measured h ha nn v ((difT u).mono_left nhdsWithin_le_nhds) ((pt.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ b=>b.2.symm))) m
   · filter_upwards[((difT u).eventually (on_shell h ha nn)).filter_mono nhdsWithin_le_nhds,eq,mn,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x f ok m n
     exact f n ok.1 m v
 · exact diffusive_response h ha yn en nn v
end AdS4CFT3.Planar.Hydro.Density
