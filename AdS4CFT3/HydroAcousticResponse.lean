import AdS4CFT3.HydroDensityStatic
/-! # Finite-frequency acoustic scaling of the actual charged retarded response
Keep z=s/q fixed off the two sound poles. The opposite physical polar
response tends to zero, including an exact cancellation of the two
nonzero static pieces of its UV trace. Both driven boundary rows hold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Sound Charge Variation
open Charge.Iso (pp mm)
def ac(z q:ℂ):E:=(q^2,q*z)
lemma acT(z:ℂ):Tendsto (ac z) (𝓝 0) (𝓝 0):=by
 have t:Tendsto (fun q:ℂ=>q^2) (𝓝 0) (𝓝 0):=by simpa only[id_eq,zero_pow (by decide:2≠0)] using (tendsto_id (x:=𝓝 (0:ℂ))).pow 2
 exact t.prodMk_nhds (by simpa only[id_eq,zero_mul] using (tendsto_id (x:=𝓝 (0:ℂ))).mul_const z)
lemma acArg{a:ℝ}(h:0<a)(ha:a<3)(z q:ℂ):Sound.arg h ha z (stat q)=pp h ha (ac z q):=by unfold Sound.arg stat pp ac zed;simp
def negUV{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ)(w:E):=Double.Jsrc ha (negArg h ha z w)+(Tc h ha w+w.1^2/(2*Tc h ha w))*src ha (negArg h ha z w)
lemma negUVA{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):AnalyticAt ℂ (negUV h ha z) 0:=by
 have t:=negA h ha z;have u:=Double.complementary_unit h ha
 have s:=((neg0 h ha z ▸ Double.sourceA ha u)).comp (f:=negArg h ha z) (x:=0) t
 have j:=((neg0 h ha z ▸ Double.normalA ha u)).comp (f:=negArg h ha z) (x:=0) t
 have n:2*Tc h ha 0≠0:=Tc0 h ha ▸ mul_ne_zero (by norm_num) (bnn h)
 exact j.fun_add (((TcA h ha).fun_add (sqA.fun_div (analyticAt_const.fun_mul (TcA h ha)) n)).fun_mul s)
theorem wave_seed{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):
 D h ha z 0=(z^2+1/2)*z ∧ nHat h ha z 0= -c0 a*z ∧ specHat h ha z 0=z^2/(DC.h a:ℂ) ∧ negUV h ha z 0=0:=by
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 obtain ⟨s,j,_⟩:=Double.spectator h ha
 refine ⟨?_,?_,?_,?_⟩
 · unfold D;rw[za0,H0];change _-(0:ℂ)*_= _;ring
 · unfold nHat;rw[C0,H0];change 0*_-((0:ℂ)^6/(2*c0 a)+c0 a)*z=_;ring
 · unfold specHat;rw[za0,neg0,Tc0,s,j];field_simp[hn,bnn h] <;> ring
 · unfold negUV;rw[neg0,Tc0,s,j,sq0];ring
theorem wave_traces{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):∀ᶠw in 𝓝 (0:E),w.1≠0 →
 let p:=Sound.arg h ha z w;let m:=negArg h ha z w
 ev ha p=w.1^3*D h ha z w ∧ W ha p 0=w.1*nHat h ha z w ∧
 ev ha m=w.1^2*specHat h ha z w ∧ W ha m 0=w.1^2*negUV h ha z w:=by
 have t:Tendsto (Sound.arg h ha z) (𝓝 0) (𝓝 0):=by simpa only[arg0] using (argA h ha z).continuousAt.tendsto
 filter_upwards[chart h ha z,t.eventually (Double.both h ha),(TcA h ha).continuousAt.tendsto.eventually_ne (Tc0 h ha ▸ bnn h)] with w ch u tn n
 let p:=Sound.arg h ha z w;let m:=negArg h ha z w
 have kp:K a p.1=w.1^2:=ch.1;have ko:K a m.1=w.1^2:=(Double.sameK a p).trans kp
 have cp:mix a p.1=Cp h ha w:=rfl
 have cm:mix a m.1= -(w.1^2*Tc h ha w):=(Double.othermix a p).trans (congrArg Neg.neg ch.2.1)
 refine ⟨ch.2.2.2,?_,?_,?_⟩
 · rw[W0 ha u.1,ch.2.2.1];unfold beta nHat;rw[kp,cp];ring
 · unfold ev beta specHat;rw[ko,cm];change ((w.1*zed z w)^2+_)*_ - _=_
   field_simp[n,tn] <;> ring
 · rw[W0 ha (p:=m) u.2];unfold negUV beta;rw[ko,cm];change _=_;field_simp[n,tn] <;> ring
lemma wave_modes{a:ℝ}(h:0<a)(ha:a<3){z:ℂ}(zn:z≠0)(dn:z^2+1/2≠0):
 Tendsto (fun q:ℂ=>q^2*mode ha (pp h ha (ac z q))) (𝓝[≠]0) (𝓝 (-c0 a*(1/(z^2+1/2)))) ∧
 Tendsto (fun q:ℂ=>mode ha (mm h ha (ac z q))) (𝓝[≠]0) (𝓝 0) ∧
 ∀ᶠq in 𝓝[≠](0:ℂ),ev ha (pp h ha (ac z q))≠0 ∧ ev ha (mm h ha (ac z q))≠0:=by
 obtain ⟨d,n,f,g⟩:=wave_seed h ha z
 have dnn:D h ha z 0≠0:=d ▸ mul_ne_zero dn zn
 have fn:specHat h ha z 0≠0:=f ▸ div_ne_zero (pow_ne_zero 2 zn) (Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne')
 have t0:=statT
 have eq:∀ᶠq in 𝓝[≠](0:ℂ),let w:=stat q;let p:=pp h ha (ac z q);let m:=mm h ha (ac z q)
 ev ha p≠0 ∧ ev ha m≠0 ∧ q^2*mode ha p=nHat h ha z w/D h ha z w ∧ mode ha m=negUV h ha z w/specHat h ha z w:=by
   filter_upwards[(t0.eventually (wave_traces h ha z)).filter_mono nhdsWithin_le_nhds,((DA h ha z).continuousAt.tendsto.comp t0 |>.eventually_ne dnn).filter_mono nhdsWithin_le_nhds,
    ((specA h ha z).continuousAt.tendsto.comp t0 |>.eventually_ne fn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with q tr a1 b1 nq
   have qn:q≠0:=nq;obtain ⟨ep,wp,em,wm⟩:=tr qn
   have pe:Sound.arg h ha z (stat q)=pp h ha (ac z q):=acArg h ha z q
   have me:negArg h ha z (stat q)=mm h ha (ac z q):=congrArg (Double.other a) pe
   rw[pe] at ep wp;rw[me] at em wm
   refine ⟨ep ▸ mul_ne_zero (pow_ne_zero 3 qn) a1,em ▸ mul_ne_zero (pow_ne_zero 2 qn) b1,?_,?_⟩
   · unfold mode;rw[wp,ep];change q^2*(q*nHat h ha z (stat q)/(q^3*D h ha z (stat q)))=_;field_simp[qn,a1]
   · unfold mode;rw[wm,em];change q^2*negUV h ha z (stat q)/(q^2*specHat h ha z (stat q))=_;field_simp[qn,b1]
 have pt:=((nA h ha z).continuousAt.tendsto.div (DA h ha z).continuousAt.tendsto dnn).comp statT
 have mt:=((negUVA h ha z).continuousAt.tendsto.div (specA h ha z).continuousAt.tendsto fn).comp statT
 rw[n,d] at pt;rw[g,zero_div] at mt
 have c: -c0 a*z/((z^2+1/2)*z)= -c0 a*(1/(z^2+1/2)):=by field_simp[zn,dn]
 rw[c] at pt
 exact ⟨(pt.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ b=>b.2.2.1.symm)),
 (mt.mono_left nhdsWithin_le_nhds).congr' (eq.mono (fun _ b=>b.2.2.2.symm)),eq.mono (fun _ b=>⟨b.1,b.2.1⟩)⟩
theorem acoustic_response{a:ℝ}(h:0<a)(ha:a<3){z ν:ℂ}(zn:z≠0)(dn:z^2+1/2≠0)(nn:ν≠0)(v:E):
 Tendsto (fun q:ℂ=>drive ha ν (pp h ha (ac z q)) v) (𝓝[≠]0) (𝓝 (shape a ν v (1/(z^2+1/2)) 0)) ∧
 ∀ᶠq in 𝓝[≠](0:ℂ),let p:=pp h ha (ac z q);let m:=mm h ha (ac z q)
 physicalRows ha ν p v (drive ha ν p v) (amp ha ν p v) (amp ha ν m v):=by
 obtain ⟨p,m,e⟩:=wave_modes h ha zn dn
 constructor
 · rw[←freeze h nn];exact measured h ha nn v ((acT z).mono_left nhdsWithin_le_nhds) p m
 · filter_upwards[((acT z).eventually (on_shell h ha nn)).filter_mono nhdsWithin_le_nhds,e,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with q f ok n
   exact f (pow_ne_zero 2 (show q≠0 from n)) ok.1 ok.2 v
end AdS4CFT3.Planar.Hydro.Density
