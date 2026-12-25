import AdS4CFT3.HorizonRNJointTrace
import AdS4CFT3.HorizonRNFiniteEntry
/-! # Regularized two-sheet energy chart at the physical master collision
In (t,v), s=κ+tv, the common t-factor cancels on each eigenbranch.
This is a jointly holomorphic chart of the actual charged bulk solution,
not a chosen continuation of ray-wise limits. -/
noncomputable section
set_option maxHeartbeats 720000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Blow
open Mode Angular Skipping
abbrev E:=ℂ × ℂ
def uv(p:E):=freq p.2 p.1
def pm(p:E):Pm:=(kval p.1,co p.1,uv p)
def eta(p:E):=Fixed.eta p.1+p.2
def nm(p:E):= -2*uv p*(co p.1/(4*(a:ℂ)))+eta p*L ah (pm p)
def ds(p:E):=eta p*M ah (pm p)-uv p*nm p
def qr(p:E):=co p.1*(nm p/ds p)
lemma pm0:pm 0=Mode.star a:=by change (kval 0,co 0,κ a+0*0)=Mode.star a;rw[zero_mul,add_zero];exact Fixed.line0
lemma uvA:AnalyticAt ℂ uv 0:=analyticAt_const.fun_add (analyticAt_snd.fun_mul analyticAt_fst)
lemma pmA:AnalyticAt ℂ pm 0:=(Jet.ka a).prod ((Jet.coa a).prod uvA)
lemma etaA:AnalyticAt ℂ eta 0:=(Fixed.etaA.comp (x:=(0:E)) (f:=Prod.fst) analyticAt_fst).fun_add analyticAt_snd
lemma LA:AnalyticAt ℂ (fun p=>L ah (pm p)) 0:=by have e:AnalyticAt ℂ (Mode.L ah) (pm 0):=pm0 ▸ Jet.Lanalytic ah;exact e.comp pmA
lemma MA:AnalyticAt ℂ (fun p=>M ah (pm p)) 0:=by have e:AnalyticAt ℂ (Mode.M ah) (pm 0):=pm0 ▸ Jet.Manalytic ah;exact e.comp pmA
lemma nmA:AnalyticAt ℂ nm 0:=((analyticAt_const.fun_mul uvA).fun_mul ((Jet.coa a).fun_div analyticAt_const (by norm_num[a]))).fun_add (etaA.fun_mul LA)
lemma dsA:AnalyticAt ℂ ds 0:=(etaA.fun_mul MA).fun_sub (uvA.fun_mul nmA)
lemma at0(v:ℂ):pm (0,v)=Mode.star a:=by change (kval 0,co 0,κ a+v*0)=Mode.star a;rw[mul_zero,add_zero];exact Fixed.line0
lemma nv(v:ℂ):nm (0,v)=aa a (1/2+v):=by
 unfold nm eta uv freq aa d0;dsimp only
 rw[at0,Jet.valL ah,Fixed.e0,show co 0=(chi a:ℂ) from zeroc a,mul_zero,add_zero]
lemma dv(v:ℂ):ds (0,v)=(Exceptional.h0:ℂ)+v*(Exceptional.e0:ℂ):=by
 rw[←ss_form];unfold ds ss;dsimp only[eta,uv,freq]
 rw[at0,Jet.valM ah,Fixed.e0,nv,mul_zero,add_zero]
lemma ds0:ds 0=(Exceptional.h0:ℂ):=by change ds (0,0)=_;rw[dv,zero_mul,add_zero]
lemma qrA:AnalyticAt ℂ qr 0:=(Jet.coa a).fun_mul (nmA.fun_div dsA (ds0 ▸ Complex.ofReal_ne_zero.mpr central_positive.ne'))
lemma qfixed(t:ℂ):qr (t,0)=Fixed.weighted t:=by
 have e:pm (t,0)=Fixed.line t:=by unfold pm uv freq Fixed.line;simp
 unfold qr ds nm eta uv freq Fixed.weighted Fixed.rr Fixed.ds Fixed.nm;dsimp only;rw[e];ring_nf
lemma qv(v:ℂ):qr (0,v)=(chi a:ℂ)*(aa a (1/2+v)/((Exceptional.h0:ℂ)+v*(Exceptional.e0:ℂ))):=by
 unfold qr;rw[nv,dv];exact congrArg (fun x=>x*(_/_)) (zeroc a)
lemma pbranch(p:E):par a p.1 (offset p.2 p.1)=pm p:=by change (kval p.1,co p.1,bv p.1+offset p.2 p.1)=(kval p.1,co p.1,uv p);rw[eqfreq];rfl
lemma ov{t:ℂ}(cn:co t≠0)(v:ℂ):offset v t=t*eta (t,v):=by
 have q:=Fixed.oterm cn
 unfold offset freq at q ⊢;unfold eta;dsimp only;linear_combination (norm:=ring) q
lemma pmok:∀ᶠp in 𝓝 (0:E),ok ah (pm p):=by have q:=pmA.continuousAt.tendsto;rw[pm0] at q;exact q.eventually (neighborhood ah)
lemma no_co:∀ᶠp in 𝓝 (0:E),co p.1≠0:=(continuous_fst.continuousAt (x:=(0:E))).tendsto.eventually Fixed.baway
theorem selected:∀ᶠp in 𝓝 (0:E),p.1≠0→
 co p.1*response ah p.1 (offset p.2 p.1)=qr p ∧ src ah p.1 (offset p.2 p.1)≠0:=by
 have dn:=dsA.continuousAt.tendsto.eventually_ne (ds0 ▸ Complex.ofReal_ne_zero.mpr central_positive.ne')
 filter_upwards [pmok,no_co,dn] with p h cn nd;intro tn
 have an:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
 have tr:=trace ah h (Cover.spectral an p.1 cn)
 have gp:=Cover.gap an p.1;change kval p.1+co p.1=p.1*co p.1/(4*(a:ℂ)) at gp
 have xx:uv p-bv p.1=p.1*eta p:=ov cn p.2
 have A:numer ah p.1 (offset p.2 p.1)=p.1*nm p:=by
   unfold numer;rw[pbranch,tr.1];change -2*uv p*(kval p.1+co p.1)+(uv p-bv p.1)*L ah (pm p)=p.1*nm p
   rw[gp,xx];unfold nm;ring
 have B:grad ah p.1 (offset p.2 p.1)=p.1*(eta p*M ah (pm p)):=by
   unfold grad;rw[pbranch,tr.2];change (uv p-bv p.1)*M ah (pm p)=_;rw[xx];ring
 have S:src ah p.1 (offset p.2 p.1)=p.1*ds p:=by rw[real_src];unfold UV.source;rw[A,B];unfold ds uv;ring
 refine ⟨?_,S ▸ mul_ne_zero tn nd⟩;unfold response qr;rw[A,S,mul_div_mul_left _ _ tn]
end AdS4CFT3.Planar.Hor.RN.Exceptional.Blow

