import AdS4CFT3.HorizonRNParityInverse
import AdS4CFT3.HorizonRNJointTrace
import AdS4CFT3.HorizonRNExceptional
/-! # Actual ingoing modes on the physical spectral quotient at Q²=3/5
The independent coordinates are η=(12/5)(K−K*) and z=s−κ.
The two KI waves are reconstructed from E+tO with t²=η; E,O themselves
are analytic without any branch choice, including at the collision. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping Kernel JointGreen
abbrev E:=ℂ × ℂ
def K(p:E):ℂ:= -(chi a:ℂ)+(5/12:ℂ)*p.1
def S(p:E):ℂ:=(kr a:ℂ)+p.2
def lift(p:E):E:=(p.1^2,p.2)
def spec(p:E):Pm:=(kval p.1,co p.1,S p)
lemma chiE:(chi a:ℂ)=12/5:=by norm_num[chi,a]
lemma Kcover(p:E):K (lift p)=kval p.1:=by rw[Kform];unfold K lift;rw[chiE]
lemma Ccover(t:ℂ):co t=(chi a:ℂ)+t:=by rw[cform,chiE]
lemma liftA:AnalyticAt ℂ lift 0:=(analyticAt_fst.pow 2).prod analyticAt_snd
lemma l0:lift 0=0:=by apply Prod.ext <;> simp[lift]
lemma liftT:Tendsto lift (𝓝 (0:E)) (𝓝 (0:E)):=by simpa only[l0] using liftA.continuousAt.tendsto
lemma SA:AnalyticAt ℂ S 0:=analyticAt_const.fun_add analyticAt_snd
lemma KA:AnalyticAt ℂ K 0:=analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_fst)
lemma specA:AnalyticAt ℂ spec 0:=(Jet.ka a).prod ((Jet.coa a).prod SA)
lemma spec0:spec 0=Mode.star a:=by unfold spec S;rw[←kE];change (kval 0,co 0,κ a+0)=Mode.star a;rw[add_zero];change (Cover.K a 0,Cover.coef a 0,κ a)=Mode.star a;rw[zeroK,zeroc];rfl
lemma okP:∀ᶠp in 𝓝 (0:E),ok ah (spec p):=by have q:=specA.continuousAt.tendsto;rw[spec0] at q;exact q.eventually (neighborhood ah)
def we(p:E):X:=seed ah^2*((5/12*p.1) • (1:X)+(2*p.2) • β ah)
def wo:X:=seed ah^2*(-U)
lemma weA:AnalyticAt ℂ we 0:=analyticAt_const.fun_mul (((analyticAt_const.fun_mul analyticAt_fst).fun_smul analyticAt_const).fun_add ((analyticAt_const.fun_mul analyticAt_snd).fun_smul analyticAt_const))
lemma we0:we 0=0:=by ext u;simp[we,ContinuousMap.smul_apply]
lemma splitW(p:E):W ah (spec p)=we (lift p)+p.1 • wo:=by
 unfold Mode.W spec S;dsimp only;rw[←kE]
 rw[←Kcover,Ccover,show κ a+p.2-κ a=p.2 by ring]
 ext u;unfold we wo K lift;simp only[ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply,ContinuousMap.neg_apply,smul_eq_mul,Prod.fst,Prod.snd];ring
def O(p:E):EndR:=Moments.OH ah (krP ah) (invSeed ah) p.2
def J(p:E):X→L[ℂ]ℂ:=Moments.JH ah (krP ah) p.2
lemma OA:AnalyticAt ℂ O 0:=(Moments.Oanalytic ah (krP ah) (invSeed ah)).comp (f:=Prod.snd) analyticAt_snd
lemma JA:AnalyticAt ℂ J 0:=(Moments.Janalytic ah (krP ah)).comp (f:=Prod.snd) analyticAt_snd
def Ae(p:E):EndR:=(O p).comp (mult (we p))
def Ro(p:E):EndR:=(O p).comp (mult wo)
lemma AeA:AnalyticAt ℂ Ae 0:=compA OA (multA weA)
lemma RoA:AnalyticAt ℂ Ro 0:=compA OA analyticAt_const
lemma Ae0:Ae 0=0:=by ext Y u;change (O 0 (we 0*Y)) u=0;rw[we0,zero_mul,map_zero];rfl
def ye:E→X:=Parity.even Ae Ro 1
def yo:E→X:=Parity.odd Ae Ro 1
lemma yeA:AnalyticAt ℂ ye 0:=Parity.evenA AeA Ae0 RoA 1
lemma yoA:AnalyticAt ℂ yo 0:=Parity.oddA AeA Ae0 RoA 1
lemma y0:ye 0=1:= (Parity.residue (R:=Ro) Ae0 (1:X)).1
lemma allowed:∀ᶠp in 𝓝 (0:E),‖p.2‖≤kr a/2:=by
 have t:ContinuousAt (fun p:E=>‖p.2‖) 0:=continuous_snd.norm.continuousAt
 have e:‖(0:E).2‖<kr a/2:=by change ‖(0:ℂ)‖<_;rw[norm_zero];have:=krP ah;positivity
 exact (t.tendsto.eventually_lt_const e).mono (fun _ h=>h.le)
lemma pos{p:E}(h:‖p.2‖≤kr a/2):0≤(S p).re:=by exact Moments.posfreq (krP ah) h
lemma actO{p:E}(h:‖p.2‖≤kr a/2)(Y:X):O p Y=Kernel.op ah (pos h) (invSeed ah) Y:=by
 unfold O;rw[Moments.trueOp ah (krP ah) _ h]
lemma actJ{p:E}(h:‖p.2‖≤kr a/2)(Y:X):J p Y=Kernel.flux a (S p) Y 0:=by
 unfold J;rw[Moments.trueJ ah (krP ah) h];rfl
lemma operator_split(p:E)(Y:X):(Ae (lift p)+p.1 • Ro (lift p)) Y=O (lift p) (W ah (spec p)*Y):=by
 rw[splitW,add_mul,smul_mul_assoc,map_add,map_smul];rfl
theorem actual:∀ᶠp in 𝓝 (0:E),Mode.sol ah (spec p)=ye (lift p)+p.1 • yo (lift p):=by
 filter_upwards[liftT.eventually (Parity.equations AeA Ae0 RoA (1:X)),okP,allowed] with p hm okp hh
 let Y:=ye (lift p)+p.1 • yo (lift p)
 have e:Y-(Ae (lift p)+p.1 • Ro (lift p)) Y=1:=Parity.collapse hm.1 hm.2
 rw[operator_split,actO (p:=lift p) hh] at e
 apply (Kernel.contracting ah okp.1 (invSeed ah) (W ah (spec p)) okp.2).fixedPoint_unique' (Kernel.fixed ah okp.1 _ _ okp.2)
 change Kernel.F ah okp.1 (invSeed ah) (W ah (spec p)) Y=Y
 have h:Y=1+Kernel.op ah okp.1 (invSeed ah) (W ah (spec p)*Y):=sub_eq_iff_eq_add.mp e
 exact h.symm
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

