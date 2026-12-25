import AdS4CFT3.HydroAcousticResponse
/-! # Resolved sound linewidth from the genuine two-source radial response
Approach either acoustic ray on its damping width s=α q+ζ q².
The joint complex two-variable limit permits detuning ζ to vary.
The result uses the actual boundary electric source (not an imposed oscillator). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Density
open Sound Variation Charge
open Charge.Iso (pp mm)
def gam(a:ℝ):ℝ:=diff a/2
def corner(w:E):E:=(w.1,w.1*w.2)
def inner(α:ℂ)(w:E):E:=(w.1^2,w.1*(α+w.1*w.2))
def near(ζ:ℂ):Filter E:=𝓝[{w:E|w.1≠0}] ((0:ℂ),ζ)
def ret{a:ℝ}(ha:a<3)(ν:ℂ)(p:E):= -(drive ha ν p (0,1)).2
def Rhat{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(w:E):=w.2*(2*α+w.1*w.2)*H h ha α (corner w)-Jhat h ha α (corner w)
lemma cornerT(ζ:ℂ):Tendsto corner (𝓝 ((0:ℂ),ζ)) (𝓝 0):=by
 have c:Continuous corner:=continuous_fst.prodMk (continuous_fst.mul continuous_snd)
 have e:corner ((0:ℂ),ζ)=0:=by apply Prod.ext <;> simp[corner]
 exact e ▸ c.tendsto _
lemma innerT(α ζ:ℂ):Tendsto (inner α) (𝓝 ((0:ℂ),ζ)) (𝓝 0):=by
 have c:Continuous (inner α):=by unfold inner;fun_prop
 have e:inner α ((0:ℂ),ζ)=0:=by apply Prod.ext <;> simp[inner]
 exact e ▸ c.tendsto _
lemma parameter{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(w:E):Sound.arg h ha α (corner w)=pp h ha (inner α w):=rfl
lemma damping{a:ℝ}(h:0<a):0<gam a:=by unfold gam diff;positivity
lemma resonance{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(w:E):D h ha α (corner w)=w.1*Rhat h ha α w:=by
 unfold D Rhat zed;change ((α+w.1*w.2)^2+1/2)*H h ha α (corner w)-w.1*Jhat h ha α (corner w)=_
 linear_combination (norm:=ring) H h ha α (corner w)*ac
lemma rT{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(ζ:ℂ):
 Tendsto (Rhat h ha α) (𝓝 ((0:ℂ),ζ)) (𝓝 (-(ζ+(gam a:ℂ)))):=by
 have hz:=((HA h ha α).continuousAt.tendsto.comp (cornerT ζ));have j:=((JA h ha α).continuousAt.tendsto.comp (cornerT ζ))
 have b:Tendsto (fun w:E=>w.2) (𝓝 ((0:ℂ),ζ)) (𝓝 ζ):=continuous_snd.continuousAt.tendsto
 have q:Tendsto (fun w:E=>w.1) (𝓝 ((0:ℂ),ζ)) (𝓝 0):=continuous_fst.continuousAt.tendsto
 have t:=((b.mul ((q.mul b).const_add (2*α))).mul hz).sub j
 rw[zero_mul,add_zero,H0,Jhat0] at t
 have v:ζ*(2*α)*α-(diff a:ℂ)/2= -(ζ+(gam a:ℂ)):=by unfold gam;push_cast;linear_combination (norm:=ring) 2*ζ*ac
 rw[v] at t;exact t
lemma nearq(ζ:ℂ):∀ᶠw in near ζ,w.1≠0:=self_mem_nhdsWithin
lemma ret_eq{a:ℝ}(h:0<a)(ha:a<3){ν:ℂ}(nn:ν≠0):∀ᶠw in 𝓝 (0:E),
 ret ha ν (pp h ha w)= -(tau h ha w*(w.1*mode ha (pp h ha w))+cP h ha w*mode ha (mm h ha w))/(cP h ha w+w.1*tau h ha w):=by
 filter_upwards[pars h ha] with w r
 have e:gap a (pp h ha w)=cP h ha w+w.1*tau h ha w:=by unfold gap;rw[r.2.1];change cP h ha w- -w.1*tau h ha w=_;ring
 have gn:cP h ha w+w.1*tau h ha w≠0:=e ▸ r.2.2.2.2.1
 unfold ret drive lin;dsimp only;rw[e,r.2.1];change -((-w.1*tau h ha w*(cP h ha w*0/8-ν*1)*mode ha (pp h ha w)-cP h ha w*(-w.1*tau h ha w*0/8-ν*1)*mode ha (mm h ha w))/(ν*(cP h ha w+w.1*tau h ha w))-(a:ℂ)*0/(2*ν))=_
 field_simp[nn,gn] <;> ring
theorem resolved_sound{a:ℝ}(h:0<a)(ha:a<3){α ζ ν:ℂ}(ac0:α^2+1/2=0)(reg:ζ+(gam a:ℂ)≠0)(nn:ν≠0):
 Tendsto (fun w:E=>w.1*ret ha ν (pp h ha (inner α w))) (near ζ)
 (𝓝 (-(DC.b a:ℂ)*α/(ζ+(gam a:ℂ)))):=by
 have an:α≠0:=by rintro rfl;norm_num at ac0
 have hn:(DC.h a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'
 have rt:=rT h ha ac0 ζ;have t:=cornerT ζ
 have qt:Tendsto (fun w:E=>w.1) (near ζ) (𝓝 0):=(continuous_fst.continuousAt.tendsto (x:=((0:ℂ),ζ))).mono_left nhdsWithin_le_nhds
 have pt:=(innerT α ζ).mono_left (nhdsWithin_le_nhds (s:={w:E|w.1≠0}))
 obtain ⟨_,nv,spec,neg⟩:=wave_seed h ha α
 have specN:specHat h ha α 0≠0:=spec ▸ div_ne_zero (pow_ne_zero 2 an) hn
 have e:∀ᶠw in near ζ,let p:=pp h ha (inner α w);let m:=mm h ha (inner α w)
 w.1^3*mode ha p=nHat h ha α (corner w)/Rhat h ha α w ∧ mode ha m=negUV h ha α (corner w)/specHat h ha α (corner w):=by
   filter_upwards[(t.eventually (wave_traces h ha α)).filter_mono nhdsWithin_le_nhds,
     (rt.eventually_ne (neg_ne_zero.mpr reg)).filter_mono nhdsWithin_le_nhds,
     (((specA h ha α).continuousAt.tendsto.comp t).eventually_ne specN).filter_mono nhdsWithin_le_nhds,nearq ζ] with w tr rn sn qn
   obtain ⟨ep,wp,em,wm⟩:=tr qn
   have pe:=parameter h ha α w
   have me:negArg h ha α (corner w)=mm h ha (inner α w):=congrArg (Double.other a) pe
   rw[pe,resonance h ha ac0] at ep;rw[pe] at wp;rw[me] at em wm
   constructor
   · unfold mode;rw[ep,wp];change w.1^3*(w.1*nHat h ha α (corner w)/(w.1^3*(w.1*Rhat h ha α w)))=_;field_simp[qn,rn]
   · unfold mode;rw[em,wm];change w.1^2*negUV h ha α (corner w)/(w.1^2*specHat h ha α (corner w))=_;field_simp[qn,sn]
 have s0:=((nA h ha α).continuousAt.tendsto.comp t).div rt (neg_ne_zero.mpr reg)
 have m0:=(((negUVA h ha α).continuousAt.tendsto.div (specA h ha α).continuousAt.tendsto specN).comp t)
 rw[nv] at s0;rw[neg,zero_div] at m0
 have s:Tendsto (fun w:E=>w.1^3*mode ha (pp h ha (inner α w))) (near ζ) (𝓝 (-c0 a*α/ -(ζ+(gam a:ℂ)))):=(s0.mono_left nhdsWithin_le_nhds).congr' (e.mono (fun _ v=>v.1.symm))
 have m:Tendsto (fun w:E=>mode ha (mm h ha (inner α w))) (near ζ) (𝓝 0):=(m0.mono_left nhdsWithin_le_nhds).congr' (e.mono (fun _ v=>v.2.symm))
 have c:=(data h ha).2.2.2.2.1.comp pt;have b:=(data h ha).2.2.2.2.2.comp pt
 have x:Tendsto (fun w:E=>w.1^2) (near ζ) (𝓝 0):=by simpa only[zero_pow (by decide:2≠0)] using qt.pow 2
 have d:=c.add (x.mul b);rw[zero_mul,add_zero] at d
 have lim:=(((b.mul s).add (c.mul (qt.mul m))).neg).div d (cn h)
 have val: -((DC.b a:ℂ)*(-c0 a*α/ -(ζ+(gam a:ℂ)))+c0 a*(0*0))/c0 a= -(DC.b a:ℂ)*α/(ζ+(gam a:ℂ)):=by field_simp[cn h,reg] <;> ring
 rw[val] at lim;apply lim.congr';filter_upwards[pt.eventually (ret_eq h ha nn)] with w eq
 rw[eq];change -(tau h ha (inner α w)*(w.1^3*mode ha (pp h ha (inner α w)))+cP h ha (inner α w)*(w.1*mode ha (mm h ha (inner α w))))/(cP h ha (inner α w)+w.1^2*tau h ha (inner α w))=w.1*(-(tau h ha (inner α w)*(w.1^2*mode ha (pp h ha (inner α w)))+cP h ha (inner α w)*mode ha (mm h ha (inner α w)))/(cP h ha (inner α w)+w.1^2*tau h ha (inner α w)));ring
end AdS4CFT3.Planar.Hydro.Density
