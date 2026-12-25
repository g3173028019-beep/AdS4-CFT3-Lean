import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic
/-! # Normal convergence gives a jointly strictly holomorphic response
A Cauchy estimate on each complex line bounds the full Fréchet norm.
The lemma avoids assuming a multivariable Hartogs/Weierstrass principle. -/
noncomputable section
open Complex Set Real Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.Joint
abbrev E:=ℂ × ℂ
lemma small{r:ℝ}(rp:0<r)(c:E):ball c r⊆ball c (3*r):=ball_subset_ball (by linarith)
lemma cauchy{r M:ℝ}(rp:0<r){c x:E}(hx:x∈ball c r){F:E→ℂ}
 (hf:DifferentiableOn ℂ F (ball c (3*r)))(bound:∀p∈ball c (3*r),‖F p‖≤M):
 ‖fderiv ℂ F x‖≤M/r:=by
  have in0: x∈ball c (3*r):=small rp c hx
  have m:0≤M:=(norm_nonneg (F x)).trans (bound x in0)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg m rp.le)
  intro v hv
  let L:=fun z:ℂ=>x+z•v
  have Ldist(z:ℂ):dist (L z) x=‖z‖:=by rw[dist_eq_norm];dsimp[L];rw[add_sub_cancel_left,norm_smul,hv,mul_one]
  have Lmem(z:ℂ)(h:‖z‖<2*r):L z∈ball c (3*r):=by
    have d:=dist_triangle (L z) x c;rw[Ldist] at d;change dist (L z) c<3*r;linarith [mem_ball.mp hx]
  have H:DifferentiableOn ℂ (fun z=>F (L z)) (ball (0:ℂ) (2*r)):=by
    change DifferentiableOn ℂ (F ∘ L) (ball 0 (2*r))
    exact hf.comp (show DifferentiableOn ℂ L (ball 0 (2*r)) by unfold L;fun_prop) (fun z h=>Lmem z (mem_ball_zero_iff.mp h))
  have cc:=H.diffContOnCl_ball (c:=0) (R:=r) (fun z hz=>by apply mem_ball_zero_iff.mpr;linarith [mem_closedBall_zero_iff.mp hz])
  have C:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp cc (fun z hz=>bound (L z) (Lmem z (by rw[mem_sphere_zero_iff_norm.mp hz];linarith)))
  have l:HasDerivAt L v 0:=by
    simpa [L] using (hasDerivAt_const (0:ℂ) x).fun_add ((hasDerivAt_id' (0:ℂ)).smul_const v)
  have l0:L 0=x:=by simp[L]
  have d:HasDerivAt (fun z=>F (L z)) ((fderiv ℂ F x) v) 0:=by
    have h:HasFDerivAt F (fderiv ℂ F x) (L 0):=l0 ▸ (hf.differentiableAt (isOpen_ball.mem_nhds in0)).hasFDerivAt
    exact h.comp_hasDerivAt 0 l
  rw[d.deriv] at C;exact C
theorem strict_sum{c:E}{r:ℝ}(rp:0<r){F:ℕ→E→ℂ}{M:ℕ→ℝ}(mf:Summable M)
 (hf:∀n,ContDiffOn ℂ 1 (F n) (ball c (3*r)))(bound:∀n p,p∈ball c (3*r)→‖F n p‖≤M n){x:E}(hx:x∈ball c r):
 HasStrictFDerivAt (fun p=>∑'n,F n p) (∑'n,fderiv ℂ (F n) x) x:=by
  have md:Summable (fun n=>M n/r):=mf.div_const r
  have d(n:ℕ)(p:E)(h:p∈ball c r):HasFDerivAt (F n) (fderiv ℂ (F n) p) p:=
    ((hf n).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (small rp c h)) |>.hasFDerivAt
  have e(n:ℕ)(p:E)(h:p∈ball c r):‖fderiv ℂ (F n) p‖≤M n/r:=
    cauchy rp h ((hf n).differentiableOn (by norm_num)) (bound n)
  have J(p:E)(h:p∈ball c r):HasFDerivAt (fun y=>∑'n,F n y) (∑'n,fderiv ℂ (F n) p) p:=
    hasFDerivAt_tsum_of_isPreconnected md isOpen_ball (convex_ball c r).isPreconnected d e (mem_ball_self rp)
       (Summable.of_norm_bounded mf (fun n=>bound n c (small rp c (mem_ball_self rp)))) h
  have ct:ContinuousOn (fun y=>∑'n,fderiv ℂ (F n) y) (ball c r):=
    continuousOn_tsum (fun n=>((hf n).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (small rp c)) md e
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt _ (ct.continuousAt (isOpen_ball.mem_nhds hx))
  filter_upwards[isOpen_ball.mem_nhds hx] with p hp using J p hp
end AdS4CFT3.Planar.Hor.Joint
