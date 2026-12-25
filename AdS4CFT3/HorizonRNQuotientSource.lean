import AdS4CFT3.HorizonRNQuotientJets
import AdS4CFT3.HorizonRNSeedBound
/-! # Single-valued physical source and expectation on the coalescing sheets
The poles of the eigenprojector are removed algebraically as a difference,
using the normalized even/odd analytic states on (η,z). The both-branch
denominator and reconstructed pure-energy numerator are analytic at η=0. -/
noncomputable section
set_option maxHeartbeats 750000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping
def c:ℂ:=(chi a:ℂ)
lemma cne:c≠0:=cpos ah
def qgap(p:E):=c^2-p.1
def xo(p:E):=K p^2/(2*qgap p)
def xe(p:E):=S p-c*xo p
def ne(p:E):= -2*S p*(5/12*p.1)+xe p*le p+p.1*xo p*lo p
def no(p:E):= -2*S p+xe p*lo p+xo p*le p
def de(p:E):=xe p*me p+p.1*xo p*mo p-S p*ne p
def do_(p:E):=xe p*mo p+xo p*me p-S p*no p
def numerator(p:E):=K p/6*(c*(no p*de p-ne p*do_ p)+ne p*de p-p.1*no p*do_ p)
def source(p:E):=de p^2-p.1*do_ p^2
def map(p:E):E:=(numerator p,source p)
def green(p:E):=numerator p/source p
lemma qg0:qgap 0≠0:=by change c^2-0≠0;rw[sub_zero];exact pow_ne_zero 2 cne
lemma qgA:AnalyticAt ℂ qgap 0:=analyticAt_const.fun_sub analyticAt_fst
lemma xoA:AnalyticAt ℂ xo 0:=(KA.pow 2).fun_div (analyticAt_const.fun_mul qgA) (mul_ne_zero (by norm_num) qg0)
lemma xeA:AnalyticAt ℂ xe 0:=SA.fun_sub (analyticAt_const.fun_mul xoA)
lemma neA:AnalyticAt ℂ ne 0:=(((analyticAt_const.fun_mul SA).fun_mul (analyticAt_const.fun_mul analyticAt_fst)).fun_add (xeA.fun_mul leA)).fun_add ((analyticAt_fst.fun_mul xoA).fun_mul loA)
lemma noA:AnalyticAt ℂ no 0:=((analyticAt_const.fun_mul SA).fun_add (xeA.fun_mul loA)).fun_add (xoA.fun_mul leA)
lemma deA:AnalyticAt ℂ de 0:=((xeA.fun_mul meA).fun_add ((analyticAt_fst.fun_mul xoA).fun_mul moA)).fun_sub (SA.fun_mul neA)
lemma doA:AnalyticAt ℂ do_ 0:=((xeA.fun_mul moA).fun_add (xoA.fun_mul meA)).fun_sub (SA.fun_mul noA)
theorem numA:AnalyticAt ℂ numerator 0:=(KA.fun_div analyticAt_const (by norm_num)).fun_mul ((((analyticAt_const.fun_mul ((noA.fun_mul deA).fun_sub (neA.fun_mul doA))).fun_add (neA.fun_mul deA)).fun_sub ((analyticAt_fst.fun_mul noA).fun_mul doA)))
theorem srcA:AnalyticAt ℂ source 0:=(deA.pow 2).fun_sub (analyticAt_fst.fun_mul (doA.pow 2))
theorem mapA:AnalyticAt ℂ map 0:=numA.prod srcA
def off(p:E):=S p-bv p.1
lemma par_eq(p:E):par a p.1 (off p)=spec p:=by change (kval p.1,co p.1,bv p.1+(S p-bv p.1))=(kval p.1,co p.1,S p);rw[show bv p.1+(S p-bv p.1)=S p by ring]
lemma ox{p:E}(h:qgap (lift p)≠0)(hc:co p.1≠0):off p=xe (lift p)+p.1*xo (lift p):=by
 have b:bv p.1=kval p.1^2/(2*co p.1):=rfl
 have H:c^2-p.1^2≠0:=h
 have C:c+p.1≠0:=by simpa only[c,Ccover] using hc
 unfold off xe xo;rw[b,Kcover,Ccover]
 change S p-kval p.1^2/(2*(c+p.1))=S p-c*(kval p.1^2/(2*(c^2-p.1^2)))+p.1*(kval p.1^2/(2*(c^2-p.1^2)))
 field_simp[H,C];ring
theorem one_sheet:∀ᶠp in 𝓝 (0:E),
 numer ah p.1 (off p)=ne (lift p)+p.1*no (lift p) ∧ src ah p.1 (off p)=de (lift p)+p.1*do_ (lift p):=by
 have cn:∀ᶠp in 𝓝 (0:E),co p.1≠0:=(Jet.coa a (p:=0)).continuousAt.tendsto.eventually_ne (by change co 0≠0;rw[cform];norm_num)
 filter_upwards[traces,okP,cn,liftT.eventually (qgA.continuousAt.tendsto.eventually_ne qg0)] with p h z hc dq
 dsimp only at h
 obtain ⟨la,ma⟩:=h
 have sc:=Cover.spectral (Complex.ofReal_ne_zero.mpr ap.ne') p.1 hc
 have tr:=trace ah z sc
 have xx:=ox dq hc
 have ka:kval p.1+co p.1=5/12*(lift p).1+p.1:=by rw[←Kcover,Ccover];unfold K;ring
 have A:numer ah p.1 (off p)=ne (lift p)+p.1*no (lift p):=by
   unfold numer;rw[par_eq,tr.1];change -2*S p*(kval p.1+co p.1)+off p*L ah (spec p)=_
   rw[ka,xx,la];unfold ne no;change _=_+p.1*_;unfold lift S;dsimp only;ring
 have B:grad ah p.1 (off p)=xe (lift p)*me (lift p)+(lift p).1*xo (lift p)*mo (lift p)+p.1*(xe (lift p)*mo (lift p)+xo (lift p)*me (lift p)):=by
   unfold grad;rw[par_eq,tr.2];change off p*M ah (spec p)=_;rw[xx,ma];unfold lift;dsimp only;ring
 refine ⟨A,?_⟩;unfold src UV.source;rw[A,B]
 have eq:Cover.b a p.1+off p=S p:=by change bv p.1+(S p-bv p.1)=_;ring
 rw[eq];unfold de do_ S lift;dsimp only;ring
def minus(p:E):E:=(-p.1,p.2)
lemma minusT:Tendsto minus (𝓝 (0:E)) (𝓝 (0:E)):=by
 have h:Continuous minus:=continuous_fst.neg.prodMk continuous_snd
 have z:minus 0=0:=by apply Prod.ext <;> simp[minus]
 simpa only[z] using h.continuousAt (x:=(0:E)).tendsto
lemma lm(p:E):lift (minus p)=lift p:=by unfold lift minus;dsimp only;rw[neg_sq]
def metric(p:E):=UV.metric (kval p.1) (co p.1) (co (-p.1)) 1
 (numer ah p.1 (off p)) (src ah p.1 (off p)) (numer ah (-p.1) (off (minus p))) (src ah (-p.1) (off (minus p)))
lemma second_sheet:∀ᶠp in 𝓝 (0:E),numer ah (-p.1) (off (minus p))=ne (lift p)-p.1*no (lift p) ∧ src ah (-p.1) (off (minus p))=de (lift p)-p.1*do_ (lift p):=by
 filter_upwards[minusT.eventually one_sheet] with p y
 rw[lm] at y
 change numer ah (-p.1) (off (minus p))=ne (lift p)+(-p.1)*no (lift p) ∧ src ah (-p.1) (off (minus p))=de (lift p)+(-p.1)*do_ (lift p) at y
 simpa only[neg_mul,←sub_eq_add_neg] using y
theorem source_product:∀ᶠp in 𝓝 (0:E),src ah p.1 (off p)*src ah (-p.1) (off (minus p))=source (lift p):=by
 filter_upwards[one_sheet,second_sheet] with p x y
 rw[x.2,y.2];change (_+p.1*_)*(_-p.1*_)=de (lift p)^2-p.1^2*do_ (lift p)^2;ring
lemma bridge(k C t A B D F:ℂ)(nt:t≠0)(dp:D+t*F≠0)(dm:D-t*F≠0):
 UV.metric k (C+t) (C-t) 1 (A+t*B) (D+t*F) (A-t*B) (D-t*F)=
 (k/6*(C*(B*D-A*F)+A*D-t^2*B*F))/((D+t*F)*(D-t*F)):=by
 unfold UV.metric;rw[show C+t-(C-t)=2*t by ring];field_simp[nt,dp,dm];ring
theorem same_source_response:∀ᶠp in 𝓝 (0:E),p.1≠0→source (lift p)≠0→metric p=green (lift p):=by
 filter_upwards[one_sheet,second_sheet,source_product] with p x y d;intro tn sd
 have prod:(de (lift p)+p.1*do_ (lift p))*(de (lift p)-p.1*do_ (lift p))=source (lift p):=by rw[←x.2,←y.2,d]
 have both:(de (lift p)+p.1*do_ (lift p))*(de (lift p)-p.1*do_ (lift p))≠0:=fun e=>sd (prod.symm.trans e)
 have c1:co p.1=c+p.1:=Ccover _
 have c2:co (-p.1)=c-p.1:=by rw[Ccover];unfold c;ring
 unfold metric;rw[←Kcover,c1,c2,x.1,x.2,y.1,y.2,bridge _ _ _ _ _ _ _ tn (left_ne_zero_of_mul both) (right_ne_zero_of_mul both),prod];rfl
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

