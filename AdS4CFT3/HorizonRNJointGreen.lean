import AdS4CFT3.HorizonRNFrequencyGreen
import AdS4CFT3.HorizonRNStationaryInverse
/-! # Joint holomorphy in complex frequency and the entire radial potential
Holomorphic control is on the actual ingoing field in C([0,1]), its UV
value, its differentiated flux, and the exact integrated trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.JointGreen
open Kernel Moments
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
theorem appA{B F:Type*}[NormedAddCommGroup B][NormedSpace ℂ B][NormedAddCommGroup F][NormedSpace ℂ F]
 {S:E→B→L[ℂ]F}{Y:E→B}{p:E}(hs:AnalyticAt ℂ S p)(hy:AnalyticAt ℂ Y p):
 AnalyticAt ℂ (fun t=>S t (Y t)) p:=by
 have b:AnalyticAt ℂ (fun q:(B→L[ℂ]F)×B=>q.1 q.2) (S p,Y p):=(ContinuousLinearMap.id ℂ (B→L[ℂ]F)).analyticAt_bilinear _
 exact b.comp (f:=fun t:E=>(S t,Y t)) (x:=p) (hs.prod hy)
theorem compA{B:Type*}[NormedAddCommGroup B][NormedSpace ℂ B]{S T:E→(B→L[ℂ]B)}{p:E}(hs:AnalyticAt ℂ S p)(ht:AnalyticAt ℂ T p):
 AnalyticAt ℂ (fun t=>(S t).comp (T t)) p:=by
 have b:AnalyticAt ℂ (fun q:(B→L[ℂ]B)×(B→L[ℂ]B)=>q.1.comp q.2) (S p,T p):=ContinuousLinearMap.analyticAt_bilinear (𝕜:=ℂ) (E:=B→L[ℂ]B) (F:=B→L[ℂ]B) (G:=B→L[ℂ]B) (ContinuousLinearMap.compL ℂ B B B) _
 exact b.comp (f:=fun t:E=>(S t,T t)) (x:=p) (hs.prod ht)
def multL:X→L[ℂ]EndR:=ContinuousLinearMap.mul ℂ X
def mult(W:X):EndR:=multL W
lemma multA{q:E→X}{p:E}(hq:AnalyticAt ℂ q p):AnalyticAt ℂ (fun t=>mult (q t)) p:=by
 have m:AnalyticAt ℂ (fun W:X=>multL W) (q p):=ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=X) (F:=EndR) multL (q p)
 exact m.comp hq
def sys{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X)(w:ℂ)(W:X):EndR:=1-(OH ha hs D w).comp (mult W)
theorem fieldA{a σ:ℝ}(ha:a<3)(hs:0<σ)(D:X){w:E→ℂ}{q:E→X}{p:E}
 (wa:AnalyticAt ℂ w p)(w0:w p=0)(qa:AnalyticAt ℂ q p)(q0:q p=0):
 AnalyticAt ℂ (fun t=>H a ((σ:ℂ)+w t) D (q t)) p:=by
 have oa:AnalyticAt ℂ (fun t=>OH ha hs D (w t)) p:=by apply AnalyticAt.comp _ wa;rw[w0];exact Oanalytic ha hs D
 have sa:AnalyticAt ℂ (fun t=>sys ha hs D (w t) (q t)) p:=analyticAt_const.fun_sub (compA oa (multA qa))
 have s0:sys ha hs D (w p) (q p)=1:=by rw[q0];ext Y u;change Y u-(OH ha hs D (w p) (0*Y)) u=Y u;rw[zero_mul,map_zero];simp
 apply Kernel.generic_inverse sa s0
 have smallw:∀ᶠt in 𝓝 p,‖w t‖<σ/2:=wa.continuousAt.norm.tendsto.eventually_lt_const (by rw[w0,norm_zero];positivity)
 have sml:∀ᶠt in 𝓝 p,small a D (q t):=by
   have h:ContinuousAt (fun t=>cost a D*‖q t‖) p:=continuousAt_const.mul qa.continuousAt.norm
   exact (h.tendsto.eventually_lt_const (show cost a D*‖q p‖<1/2 by rw[q0];norm_num)).mono fun _ ht=>ht.le
 filter_upwards [smallw,sml] with t wt qt
 unfold sys;rw[trueOp ha hs D wt.le]
 change H a ((σ:ℂ)+w t) D (q t)-Kernel.op ha (posfreq hs wt.le) D (q t*H a ((σ:ℂ)+w t) D (q t))=1
 rw[←fixed_form ha (posfreq hs wt.le) D _ qt];abel
theorem fluxA{a σ:ℝ}(ha:a<3)(hs:0<σ){w:E→ℂ}{Y:E→X}{p:E}
 (wa:AnalyticAt ℂ w p)(w0:w p=0)(ya:AnalyticAt ℂ Y p):
 AnalyticAt ℂ (fun t=>Kernel.flux a ((σ:ℂ)+w t) (Y t) 0) p:=by
 have ja:AnalyticAt ℂ (fun t=>JH ha hs (w t)) p:=by apply AnalyticAt.comp _ wa;rw[w0];exact Janalytic ha hs
 apply (appA ja ya).congr
 have sm:=wa.continuousAt.norm.tendsto.eventually_lt_const (show ‖w p‖<σ/2 by rw[w0,norm_zero];positivity)
 filter_upwards[sm] with t wt;rw[trueJ ha hs wt.le];rfl
end AdS4CFT3.Planar.Hor.RN.JointGreen

