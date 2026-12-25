import AdS4CFT3.HorizonRNLinearGreen
import AdS4CFT3.PlanarAnalyticResolvent
import Mathlib.Analysis.Normed.Operator.Mul
/-! # Fixed-frequency holomorphy of the entire charged incoming bulk profile
This is a Banach-space inverse on the actual infinitely many radial degrees of
freedom. It works for an arbitrary analytic change of the residual potential,
including arbitrary complex momentum near the central seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Kernel
abbrev EndR:=X→L[ℂ]X
def pert{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D:X):X→L[ℂ]EndR:=
 ((ContinuousLinearMap.compL ℂ X X X) (op ha hs D)).comp (ContinuousLinearMap.mul ℂ X)
lemma pert_apply{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W Y:X):pert ha hs D W Y=op ha hs D (W*Y):=rfl
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
theorem generic_inverse {B:Type*}[NormedAddCommGroup B][NormedSpace ℂ B][CompleteSpace B]
 {sys:E→(B→L[ℂ]B)}{z:E}{Y:E→B}{e:B}(sa:AnalyticAt ℂ sys z)(s0:sys z=1)(eq:∀ᶠt in 𝓝 z,sys t (Y t)=e):
 AnalyticAt ℂ Y z:=by
 have iv:AnalyticAt ℂ Ring.inverse (sys z):=by rw[s0];exact analyticAt_inverse (𝕜:=ℂ) (1:(B→L[ℂ]B)ˣ)
 have gm:AnalyticAt ℂ (fun t=>(Ring.inverse (sys t)) e) z:=((ContinuousLinearMap.apply ℂ B e).analyticAt _).comp (iv.comp sa)
 have su:∀ᶠt in 𝓝 z,IsUnit (sys t):=sa.continuousAt.preimage_mem_nhds ((show IsOpen {i:B→L[ℂ]B|IsUnit i} from Units.isOpen).mem_nhds (show IsUnit (sys z) by rw[s0];exact isUnit_one))
 apply gm.congr;filter_upwards [su,eq] with t unit ok;rw[←ok]
 change (Ring.inverse (sys t)*sys t) (Y t)=Y t
 rw[Ring.inverse_mul_cancel _ unit];rfl
theorem fixed_analytic{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D:X){q:E→X}{z:E}
 (hq:AnalyticAt ℂ q z)(q0:q z=0):AnalyticAt ℂ (fun t=>H a s D (q t)) z:=by
 let sys:=fun t:E=>(1:EndR)-pert ha hs D (q t)
 have s0:sys z=1:=by unfold sys;rw[q0,(pert ha hs D).map_zero];ext Y u;change Y u-0=Y u;ring
 have sa:AnalyticAt ℂ sys z:=by
   have pc:AnalyticAt ℂ (pert ha hs D) (q z):=ContinuousLinearMap.analyticAt _ _
   exact analyticAt_const.fun_sub (pc.comp hq)
 apply generic_inverse sa s0
 have sm:∀ᶠt in 𝓝 z,small a D (q t):=by
   have b:ContinuousAt (fun t=>cost a D*‖q t‖) z:=continuousAt_const.mul hq.continuousAt.norm
   exact (b.tendsto.eventually_lt_const (show cost a D*‖q z‖<1/2 by rw[q0];norm_num)).mono fun t h=>h.le
 filter_upwards [sm] with t ok
 change H a s D (q t)-op ha hs D (q t*H a s D (q t))=1
 rw[←fixed_form ha hs D _ ok];abel
end AdS4CFT3.Planar.Hor.RN.Kernel

