import AdS4CFT3.HorizonRNQuotientMode
/-! # Branch-free boundary data in physical momentum and frequency
The true odd-field boundary value, differentiated flux and radial average
each split analytically into even and odd components in the physical
coordinates. Thus both independent traces L and M descend algebraically. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping Kernel JointGreen
def ze(p:E):=DC.lift (ye p) 0
def zo(p:E):=DC.lift (yo p) 0
def ve(p:E):=(Core.mode a 0:ℂ)*ze p
def vo(p:E):=(Core.mode a 0:ℂ)*zo p
def ue(p:E):X:=we p*ye p+p.1 • (wo*yo p)
def uo(p:E):X:=we p*yo p+wo*ye p
def pe(p:E):=(Core.P a 0:ℂ)*ze p-J p (ue p)/(Core.mode a 0:ℂ)
def po(p:E):=(Core.P a 0:ℂ)*zo p-J p (uo p)/(Core.mode a 0:ℂ)
def be(p:E):=avgCLM (seed ah*ye p)
def bo(p:E):=avgCLM (seed ah*yo p)
def le(p:E):=K p*ve p+2*((chi a:ℂ)*be p+p.1*bo p)
def lo(p:E):=K p*vo p+2*((chi a:ℂ)*bo p+be p)
def me(p:E):=K p*pe p-((chi a:ℂ)*ve p+p.1*vo p)
def mo(p:E):=K p*po p-((chi a:ℂ)*vo p+ve p)
lemma eva{g:E→X}(h:AnalyticAt ℂ g 0):AnalyticAt ℂ (fun t=>DC.lift (g t) 0) 0:=((ContinuousMap.evalCLM ℂ (DC.clip 0):X→L[ℂ]ℂ).analyticAt _).comp h
lemma avgA{g:E→X}(h:AnalyticAt ℂ g 0):AnalyticAt ℂ (fun t=>avgCLM (seed ah*g t)) 0:=(avgCLM.analyticAt _).comp (analyticAt_const.fun_mul h)
lemma veA:AnalyticAt ℂ ve 0:=analyticAt_const.fun_mul (eva yeA)
lemma voA:AnalyticAt ℂ vo 0:=analyticAt_const.fun_mul (eva yoA)
lemma ueA:AnalyticAt ℂ ue 0:=(weA.fun_mul yeA).fun_add (analyticAt_fst.fun_smul (analyticAt_const.fun_mul yoA))
lemma uoA:AnalyticAt ℂ uo 0:=(weA.fun_mul yoA).fun_add (analyticAt_const.fun_mul yeA)
lemma peA:AnalyticAt ℂ pe 0:=(analyticAt_const.fun_mul (eva yeA)).fun_sub ((appA JA ueA).fun_div analyticAt_const (nseed a 0))
lemma poA:AnalyticAt ℂ po 0:=(analyticAt_const.fun_mul (eva yoA)).fun_sub ((appA JA uoA).fun_div analyticAt_const (nseed a 0))
lemma beA:AnalyticAt ℂ be 0:=avgA yeA
lemma boA:AnalyticAt ℂ bo 0:=avgA yoA
theorem leA:AnalyticAt ℂ le 0:=(KA.fun_mul veA).fun_add (analyticAt_const.fun_mul ((analyticAt_const.fun_mul beA).fun_add (analyticAt_fst.fun_mul boA)))
theorem loA:AnalyticAt ℂ lo 0:=(KA.fun_mul voA).fun_add (analyticAt_const.fun_mul ((analyticAt_const.fun_mul boA).fun_add beA))
theorem meA:AnalyticAt ℂ me 0:=(KA.fun_mul peA).fun_sub ((analyticAt_const.fun_mul veA).fun_add (analyticAt_fst.fun_mul voA))
theorem moA:AnalyticAt ℂ mo 0:=(KA.fun_mul poA).fun_sub ((analyticAt_const.fun_mul voA).fun_add veA)
lemma prod_split(p:E):(we (lift p)+p.1 • wo)*(ye (lift p)+p.1 • yo (lift p))=ue (lift p)+p.1 • uo (lift p):=by
 ext u;unfold ue uo;simp only[ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul];change _=_+p.1*_ ;unfold lift;dsimp only;ring
lemma pieces:∀ᶠp in 𝓝 (0:E),let q:=lift p
 fld ah (spec p) 0=ve q+p.1*vo q ∧
 mom ah (spec p) 0=pe q+p.1*po q ∧
 average (rad ah (spec p))=be q+p.1*bo q:=by
 filter_upwards[actual,okP,allowed] with p hh okp hw;dsimp only
 have z0:z ah (spec p) 0=ze (lift p)+p.1*zo (lift p):=by rw[←z_eq ah okp (by norm_num),hh];rfl
 have pf:W ah (spec p)*Mode.sol ah (spec p)=ue (lift p)+p.1 • uo (lift p):=by rw[splitW,hh,prod_split]
 have ir:Iflux ah (spec p) 0=J (lift p) (ue (lift p))+p.1*J (lift p) (uo (lift p)):=by
   unfold Iflux;rw[pf];change Kernel.flux a (S (lift p)) _ 0=_
   rw[←actJ (p:=lift p) hw,map_add,map_smul];rfl
 refine ⟨?_,?_,?_⟩
 · unfold fld;rw[z0];unfold ve vo;ring
 · simp only[mom,Mode.R,Planar.f0,Complex.ofReal_one,one_mul,div_one,z0,ir];unfold pe po;ring
 · change avgCLM (seed ah*Mode.sol ah (spec p))=_
   rw[hh,mul_add,mul_smul_comm,map_add,map_smul];rfl
theorem traces:∀ᶠp in 𝓝 (0:E),let q:=lift p
 L ah (spec p)=le q+p.1*lo q ∧ M ah (spec p)=me q+p.1*mo q:=by
 filter_upwards[pieces] with p g;dsimp only at g ⊢
 obtain ⟨h,m,b⟩:=g
 constructor
 · unfold L;rw[h,b];change kval p.1*_+2*co p.1*_=_
   rw[←Kcover,Ccover];unfold le lo;change _=_+p.1*_;unfold lift;dsimp only;ring
 · unfold M;rw[h,m];change kval p.1*_-co p.1*_=_
   rw[←Kcover,Ccover];unfold me mo;change _=_+p.1*_;unfold lift;dsimp only;ring
theorem centre:le 0=(L0 a:ℂ) ∧ me 0=(M0 a:ℂ):=by
 have h:=traces.self_of_nhds;change L ah (spec 0)=le (lift 0)+(0:ℂ)*lo (lift 0) ∧ M ah (spec 0)=me (lift 0)+(0:ℂ)*mo (lift 0) at h
 rw[spec0,l0,Jet.valL ah,Jet.valM ah,zero_mul,zero_mul,add_zero,add_zero] at h
 exact ⟨h.1.symm,h.2.symm⟩
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

