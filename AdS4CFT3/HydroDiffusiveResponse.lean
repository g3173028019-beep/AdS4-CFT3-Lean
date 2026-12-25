import AdS4CFT3.HydroDensityStatic
/-! # Joint finite-frequency heat/charge scaling from the two integrated fields
Set x=k² and s=x y. The sound response contributes a static background while
the heat/charge term retains its full y dependence. At y=0 we use the separate
exact static derivation; no limit in y is exchanged here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Sound Charge Variation
open Charge.Iso (pp mm ss M special)
def dif(y x:ℂ):E:=(x,x*y)
lemma difT(y:ℂ):Tendsto (dif y) (𝓝 0) (𝓝 0):=tendsto_id.prodMk_nhds (by simpa only[id_eq,zero_mul] using (tendsto_id (x:=𝓝 (0:ℂ))).mul_const y)
abbrev PosArgs:=E × E
def posTr(y:ℂ)(w:PosArgs):E:=
 let x:=w.1.1;let c:=w.1.2;let S:=w.2.1;let M:=w.2.2
 ((y-x/(2*c))*(y*S-M)+y*(1+x/c),(y-x/(2*c))*(x*S+2*c*M)-2*y*(x+c))
def negTr(y:ℂ)(w:ℂ×E):E:=(resolved y w.1 w.2.1 w.2.2,uvHat y w.1 w.2.1 w.2.2)
lemma posC{a:ℝ}(h:0<a)(y:ℂ):ContinuousAt (posTr y) ((0,c0 a),(0,1/2)):=by
 unfold posTr;dsimp only;fun_prop (disch:=first | exact cn h | exact mul_ne_zero (by norm_num) (cn h))
lemma negC{a:ℝ}(h:0<a)(y S M:ℂ):ContinuousAt (negTr y) ((DC.b a:ℂ),S,M):=by
 unfold negTr resolved uvHat;fun_prop (disch:=first | exact bnn h | exact mul_ne_zero (by norm_num) (bnn h))
lemma pos0(a:ℝ)(y:ℂ):posTr y ((0,c0 a),(0,1/2))=(y/2,-c0 a*y):=by unfold posTr;apply Prod.ext <;> dsimp only <;> ring
lemma neg0{a:ℝ}(h:0<a)(ha:a<3)(y:ℂ):negTr y ((DC.b a:ℂ),1/(DC.h a:ℂ),(dc a:ℂ)/(DC.h a:ℂ))=
 ((y+(dc a:ℂ))*(y-special a)/(DC.h a:ℂ),(DC.h a:ℂ)*(special a-y)):=by
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 unfold negTr resolved uvHat special;apply Prod.ext <;> dsimp only <;> field_simp[hn,bnn h] <;> unfold dc <;> rw[hb h] <;> push_cast <;> ring
def zP{a:ℝ}(h:0<a)(ha:a<3)(w:E):PosArgs:=((w.1,cP h ha w),(sp h ha w,mp h ha w))
def zM{a:ℝ}(h:0<a)(ha:a<3)(w:E):ℂ×E:=(tau h ha w,ss h ha w,M h ha w)
lemma dif_data{a:ℝ}(h:0<a)(ha:a<3)(y:ℂ):
 Tendsto (fun x=>posTr y (zP h ha (dif y x))) (𝓝 0) (𝓝 (y/2,-c0 a*y)) ∧
 Tendsto (fun x=>negTr y (zM h ha (dif y x))) (𝓝 0) (𝓝 ((y+(dc a:ℂ))*(y-special a)/(DC.h a:ℂ),(DC.h a:ℂ)*(special a-y))):=by
 obtain ⟨sp,mp,ss,mm,c,b⟩:=data h ha
 have d:=difT y;have x:Tendsto (fun w:E=>w.1) (𝓝 0) (𝓝 0):=continuous_fst.continuousAt.tendsto
 rw[←pos0,←neg0 h ha];exact ⟨(posC h y).tendsto.comp (((x.prodMk_nhds c).prodMk_nhds (sp.prodMk_nhds mp)).comp d),
 (negC h y _ _).tendsto.comp ((b.prodMk_nhds (ss.prodMk_nhds mm)).comp d)⟩
lemma dif_traces{a:ℝ}(h:0<a)(ha:a<3)(y:ℂ):∀ᶠx in 𝓝[≠](0:ℂ),let w:=dif y x;let p:=pp h ha w;let m:=mm h ha w
 ev ha p=x^2*(posTr y (zP h ha w)).1 ∧ W ha p 0=x*(posTr y (zP h ha w)).2 ∧
 ev ha m=x^2*(negTr y (zM h ha w)).1 ∧ W ha m 0=x^2*(negTr y (zM h ha w)).2:=by
 filter_upwards[((difT y).eventually (pars h ha)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x r nx
 have xn:x≠0:=nx;let w:=dif y x;let p:=pp h ha w;let m:=mm h ha w
 obtain ⟨k,cm,tn,cp,_,u,o⟩:=r
 have kp:K a p.1=x:=k;have mk:K a m.1=x:=(Double.sameK a p).trans kp
 have sn:p.2=x*y:=rfl
 have cp':cP h ha w≠0:=cp
 have tr:=moments h ha (p:=p) u cp (kp ▸ xn)
 have mt:=resolved_trace h ha (p:=m) o xn tn mk cm (rfl:m.2=x*y)
 dsimp only at tr;rw[sn,kp] at tr
 have b:beta a p=x^2/(2*cP h ha w):=by unfold beta;rw[kp];rfl
 rw[b] at tr;refine ⟨?_,?_,mt.1,mt.2.1⟩
 · rw[tr.1];change (x*y-x^2/(2*cP h ha w))*(x*y*sp h ha w-x*mp h ha w)+x*y*x*(x+cP h ha w)/cP h ha w=x^2*((y-x/(2*cP h ha w))*(y*sp h ha w-mp h ha w)+y*(1+x/cP h ha w));field_simp[cp'] <;> ring
 · rw[tr.2];change (x*y-x^2/(2*cP h ha w))*(x*sp h ha w+2*cP h ha w*mp h ha w)-2*(x*y)*(x+cP h ha w)=x*((y-x/(2*cP h ha w))*(x*sp h ha w+2*cP h ha w*mp h ha w)-2*y*(x+cP h ha w));ring
theorem diffusive_response{a:ℝ}(h:0<a)(ha:a<3){y ν:ℂ}(yn:y+(dc a:ℂ)≠0)(regular:y≠special a)(nn:ν≠0)(v:E):
 Tendsto (fun x:ℂ=>drive ha ν (pp h ha (dif y x)) v) (𝓝[≠]0) (𝓝 (shape a ν v 2 (-(DC.h a:ℂ)^2/(y+(dc a:ℂ))))) ∧
 ∀ᶠx in 𝓝[≠](0:ℂ),let p:=pp h ha (dif y x);let m:=mm h ha (dif y x)
 physicalRows ha ν p v (drive ha ν p v) (amp ha ν p v) (amp ha ν m v):=by
 by_cases y0:y=0
 · subst y;have eq:dif 0=stat:=by funext x;unfold dif stat;rw[mul_zero]
   rw[eq,zero_add];exact static_response h ha nn v
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 have eo:(y+(dc a:ℂ))*(y-special a)/(DC.h a:ℂ)≠0:=div_ne_zero (mul_ne_zero yn (sub_ne_zero.mpr regular)) hn
 obtain ⟨p,m⟩:=dif_data h ha y
 have pD:=(continuous_fst.tendsto _).comp p;have pN:=(continuous_snd.tendsto _).comp p
 have mD:=(continuous_fst.tendsto _).comp m;have mN:=(continuous_snd.tendsto _).comp m
 have u0: -c0 a*y/(y/2)= -c0 a*2:=by field_simp[y0]
 have v0:(DC.h a:ℂ)*(special a-y)/((y+(dc a:ℂ))*(y-special a)/(DC.h a:ℂ))= -(DC.h a:ℂ)^2/(y+(dc a:ℂ)):=by field_simp[yn,sub_ne_zero.mpr regular,hn] <;> ring
 have ppT:=pN.div pD (div_ne_zero y0 (by norm_num));have mmT:=mN.div mD eo;dsimp only at ppT mmT;rw[u0] at ppT;rw[v0] at mmT
 have eq:∀ᶠx in 𝓝[≠](0:ℂ),let w:=dif y x;let P:=posTr y (zP h ha w);let M:=negTr y (zM h ha w)
 let p:=pp h ha w;let m:=mm h ha w
 ev ha p≠0 ∧ ev ha m≠0 ∧ x*mode ha p=P.2/P.1 ∧ mode ha m=M.2/M.1:=by
   filter_upwards[dif_traces h ha y,(pD.eventually_ne (div_ne_zero y0 (by norm_num))).filter_mono nhdsWithin_le_nhds,
    (mD.eventually_ne eo).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x r pn mn n
   have xn:x≠0:=n;obtain ⟨f,j,b,g⟩:=r
   refine ⟨f ▸ mul_ne_zero (pow_ne_zero 2 xn) pn,b ▸ mul_ne_zero (pow_ne_zero 2 xn) mn,?_,?_⟩
   · unfold mode;rw[j,f];field_simp[xn,pn]
   · unfold mode;rw[g,b];field_simp[xn,mn]
 constructor
 · rw[←freeze h nn];exact measured h ha nn v ((difT y).mono_left nhdsWithin_le_nhds)
    ((ppT.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ b=>b.2.2.1.symm)))
    ((mmT.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ b=>b.2.2.2.symm)))
 · filter_upwards[((difT y).eventually (on_shell h ha nn)).filter_mono nhdsWithin_le_nhds,eq,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x f ok n
   exact f n ok.1 ok.2.1 v
end AdS4CFT3.Planar.Hydro.Density
