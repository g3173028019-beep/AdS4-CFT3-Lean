import AdS4CFT3.HydroDensityBase
/-! # A genuinely static boundary measurement and the independent equation of state
At exactly s=0, both Robin sources are nonzero at small nonzero momentum.
Thus no interchange of a dynamical and a static limit enters the extraction
of the full isothermal susceptibility. The separate diffusive weight gives
only the incoherent, fixed-pressure part. L=1; restore r_h/g² for the density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Charge Sound Variation
open Charge.Iso (pp mm ss M)
def stat(x:ℂ):E:=(x,0)
lemma statT:Tendsto stat (𝓝 0) (𝓝 0):=tendsto_id.prodMk_nhds tendsto_const_nhds
def sp{a:ℝ}(h:0<a)(ha:a<3)(w:E):=src ha (pp h ha w)
def mp{a:ℝ}(h:0<a)(ha:a<3)(w:E):=mom ha 0 (pp h ha w)
lemma data{a:ℝ}(h:0<a)(ha:a<3):
 Tendsto (sp h ha) (𝓝 0) (𝓝 0) ∧ Tendsto (mp h ha) (𝓝 0) (𝓝 (1/2)) ∧
 Tendsto (ss h ha) (𝓝 0) (𝓝 (1/(DC.h a:ℂ))) ∧ Tendsto (M h ha) (𝓝 0) (𝓝 ((dc a:ℂ)/(DC.h a:ℂ))) ∧
 Tendsto (cP h ha) (𝓝 0) (𝓝 (c0 a)) ∧ Tendsto (tau h ha) (𝓝 0) (𝓝 (DC.b a:ℂ)):=by
 have t:Tendsto (pp h ha) (𝓝 0) (𝓝 0):=by simpa only[Charge.Iso.p0] using (Charge.Iso.ppA h ha).continuousAt.tendsto
 have mz:M h ha 0=(dc a:ℂ)/(DC.h a:ℂ):=by unfold Charge.Iso.M;rw[Charge.Iso.m0,seedM h ha]
 have m0:mom ha 0 0=1/2:=by rw[mom0];norm_num
 exact ⟨(by change Tendsto (src ha ∘ pp h ha) _ _;simpa only[src0] using (Double.sourceA ha (Sunit0 ha)).continuousAt.tendsto.comp t),
 (by change Tendsto (mom ha 0 ∘ pp h ha) _ _;simpa only[m0] using (momA ha 0).continuousAt.tendsto.comp t),
 (by simpa only[Charge.Iso.ss0] using (Charge.Iso.sA h ha).continuousAt.tendsto),
 (by simpa only[mz] using (Charge.Iso.MA h ha).continuousAt.tendsto),
 (by simpa only[cp0] using (cPA h ha).continuousAt.tendsto),
 (by rw[←tLine h ha 0];exact (ta h ha).continuousAt.tendsto)⟩
lemma identity{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝[≠](0:ℂ),
 let w:=stat x;let p:=pp h ha w;let m:=mm h ha w
 ev ha p≠0 ∧ ev ha m≠0 ∧ x*mode ha p= -2*cP h ha w-x*sp h ha w/mp h ha w ∧
 mode ha m=2*tau h ha w-ss h ha w/M h ha w:=by
 obtain ⟨_,mpT,_,mmT,_,_⟩:=data h ha
 have dm:(dc a:ℂ)/(DC.h a:ℂ)≠0:=div_ne_zero (Complex.ofReal_ne_zero.mpr (dcp h).ne') (Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne')
 filter_upwards[(statT.eventually (pars h ha)).filter_mono nhdsWithin_le_nhds,
 ((mpT.comp statT).eventually_ne (by norm_num:(1/2:ℂ)≠0)).filter_mono nhdsWithin_le_nhds,
 ((mmT.comp statT).eventually_ne dm).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x r pn mn nx
 have xn:x≠0:=nx;let w:=stat x;let p:=pp h ha w;let m:=mm h ha w
 obtain ⟨k,c,tn,cp,_,u,o⟩:=r
 have mk:K a m.1=x:=(Double.sameK a p).trans k
 have mc:mix a m.1= -x*tau h ha w:=c
 have cn:mix a m.1≠0:=mc ▸ mul_ne_zero (neg_ne_zero.mpr xn) tn
 have kp:K a p.1=x:=k;have hp:=static_mode h ha u cp (kp ▸ xn) (p:=p) rfl pn
 have hm:=static_mode h ha o cn (mk ▸ xn) (p:=m) rfl mn
 rw[kp] at hp;rw[mk] at hm
 refine ⟨hp.1 ▸ div_ne_zero (mul_ne_zero (pow_ne_zero 3 xn) pn) (mul_ne_zero (by norm_num) cp),
 hm.1 ▸ div_ne_zero (mul_ne_zero (pow_ne_zero 3 xn) mn) (mul_ne_zero (by norm_num) cn),hp.2,?_⟩
 apply mul_left_cancel₀ xn;rw[hm.2,mc];change -2*(-x*tau h ha w)-x*ss h ha w/M h ha w=_;ring
def shape(a:ℝ)(ν:ℂ)(v:E)(D V:ℂ):E:=
 (4*D*lin (c0 a) ν v/3,(DC.b a:ℂ)*D*lin (c0 a) ν v/ν+v.2*V-(a:ℂ)*v.1/(2*ν))
lemma freeze{a:ℝ}(h:0<a){ν:ℂ}(nn:ν≠0)(v:E)(D V:ℂ):frozen a ν v (-c0 a*D) V=shape a ν v D V:=by
 unfold frozen pack shape lin;apply Prod.ext <;> dsimp only <;> field_simp[cn h,nn] <;> ring
lemma split_eq{a:ℝ}(h:0<a):2*(DC.b a:ℂ)-1/(dc a:ℂ)= -(DC.h a:ℂ)^2/(dc a:ℂ):=by
 rw[hb h];have d:(dc a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (dcp h).ne'
 field_simp[d];unfold dc;push_cast;ring
theorem static_response{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0)(v:E):
 Tendsto (fun x:ℂ=>drive ha ν (pp h ha (stat x)) v) (𝓝[≠]0)
 (𝓝 (shape a ν v 2 (-(DC.h a:ℂ)^2/(dc a:ℂ)))) ∧
 ∀ᶠx in 𝓝[≠](0:ℂ),let p:=pp h ha (stat x);let m:=mm h ha (stat x)
 physicalRows ha ν p v (drive ha ν p v) (amp ha ν p v) (amp ha ν m v):=by
 obtain ⟨s,m,t,M,c,b⟩:=data h ha
 have d:(dc a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (dcp h).ne'
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 have u:Tendsto (fun x:ℂ=>x*mode ha (pp h ha (stat x))) (𝓝[≠]0) (𝓝 (-c0 a*2)):=by
   have t0:=((c.comp statT).const_mul (-2)).sub ((tendsto_id.mul (s.comp statT)).div (m.comp statT) (by norm_num))
   have tgt:(-2:ℂ)*c0 a-0*0/(1/2)= -c0 a*2:=by ring
   rw[tgt] at t0;exact (t0.mono_left nhdsWithin_le_nhds).congr' ((identity h ha).mono (fun _ e=>e.2.2.1.symm))
 have vv:Tendsto (fun x:ℂ=>mode ha (mm h ha (stat x))) (𝓝[≠]0) (𝓝 (-(DC.h a:ℂ)^2/(dc a:ℂ))):=by
   have t0:=((b.comp statT).const_mul 2).sub ((t.comp statT).div (M.comp statT) (div_ne_zero d hn))
   have tgt:2*(DC.b a:ℂ)-(1/(DC.h a:ℂ))/((dc a:ℂ)/(DC.h a:ℂ))= -(DC.h a:ℂ)^2/(dc a:ℂ):=by rw[←split_eq h];field_simp[d,hn]
   rw[tgt] at t0;exact (t0.mono_left nhdsWithin_le_nhds).congr' ((identity h ha).mono (fun _ e=>e.2.2.2.symm))
 constructor
 · rw[←freeze h nn];exact measured h ha nn v (statT.mono_left nhdsWithin_le_nhds) u vv
 · filter_upwards[(statT.eventually (on_shell h ha nn)).filter_mono nhdsWithin_le_nhds,identity h ha,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x eq r n
   exact eq n r.1 r.2.1 v
end AdS4CFT3.Planar.Hydro.Density
