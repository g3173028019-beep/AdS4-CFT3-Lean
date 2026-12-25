import AdS4CFT3.HorizonComplexUV
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! # Jointly holomorphic source–response data in an open neighborhood
Retain C¹ control to obtain a jointly holomorphic inverse, not just a
homeomorphism differentiable at one point. -/
noncomputable section
open Complex Real Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor
namespace Joint
theorem c1_sum{c:E}{r:ℝ}(rp:0<r){F:ℕ→E→ℂ}{M:ℕ→ℝ}(mf:Summable M)
 (hf:∀n,ContDiffOn ℂ 1 (F n) (ball c (3*r)))(bound:∀n p,p∈ball c (3*r)→‖F n p‖≤M n):
 ContDiffOn ℂ 1 (fun p=>∑'n,F n p) (ball c r):=by
  have d(p:E)(h:p∈ball c r):HasFDerivAt (fun y=>∑'n,F n y) (∑'n,fderiv ℂ (F n) p) p:=(strict_sum rp mf hf bound h).hasFDerivAt
  have e(n:ℕ)(p:E)(h:p∈ball c r):‖fderiv ℂ (F n) p‖≤M n/r:=cauchy rp h ((hf n).differentiableOn (by norm_num)) (bound n)
  have ct:ContinuousOn (fun y=>∑'n,fderiv ℂ (F n) y) (ball c r):=
    continuousOn_tsum (fun n=>((hf n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (small rp c)) (mf.div_const r) e
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) isOpen_ball).2
  refine ⟨fun x hx=>(d x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply contDiffOn_zero.mpr;exact ct.congr (fun p hp=>(d p hp).fderiv)
end Joint
namespace UV
open Frob Joint
lemma c1_uv(m:ℕ):ContDiffOn ℂ 1 (uv m) (ball ctr (1/16)):=by
  have g(n:ℕ):ContDiffOn ℂ 1 (fun z:E=>term m z.1 z.2 1 n) (ball ctr (3*(1/16))):=by
    unfold term;apply ContDiffOn.mul _ contDiffOn_const;exact contDiffOn_const.mul (coeffC n).1
  exact c1_sum (by norm_num) (F:=fun n z=>term m z.1 z.2 1 n) (Ws m) g (fun n _ h=>bound_term (region h) (by norm_num))
lemma c1_map {p:E}(h:close p):ContDiffAt ℂ 1 map p:=by
  have t:ContDiffAt ℂ 1 toSK p:=by unfold toSK;fun_prop
  have v:ContDiffAt ℂ 1 value p:=((c1_uv 0).contDiffAt (isOpen_ball.mem_nhds h)).comp p t
  have sl:ContDiffAt ℂ 1 slope p:=(((c1_uv 1).contDiffAt (isOpen_ball.mem_nhds h)).comp p t).neg
  have f:ContDiffAt ℂ 1 freq p:=by unfold freq;fun_prop
  have m:ContDiffAt ℂ 1 M p:=by unfold M;fun_prop
  have a:ContDiffAt ℂ 1 A p:=by unfold A;fun_prop
  have b:ContDiffAt ℂ 1 B p:=by unfold B;fun_prop
  have n:ContDiffAt ℂ 1 N p:=by unfold N;fun_prop
  have s:ContDiffAt ℂ 1 S p:=by unfold S;fun_prop
  exact n.prodMk s
end UV
end AdS4CFT3.Planar.Hor
