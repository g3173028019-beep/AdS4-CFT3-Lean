import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic
/-! # Smooth charged hyperbolic replica saddle of Euclidean AdS₄
AdS radius is one. We use f=r²−1−2M/r−Q²/r² and the orientation M=Q.
This fixes the mass sign by requiring the horizon equation directly.
The half-BPS relation is the published gauged-SUGRA input, not a solved
Killing-spinor equation. -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set
open scoped Topology
def f(M Q r:ℝ):=r^2-1-2*M/r-Q^2/r^2
def fp(M Q r:ℝ):=2*r+2*M/r^2+2*Q^2/r^3
def fpp(M Q r:ℝ):=2-4*M/r^3-6*Q^2/r^4
def h(q:ℝ):=(q+1)/(2*q)
def charge(R:ℝ):=R*(R-1)
def μ(R:ℝ):=R-1
def A(Q R r:ℝ):=Q/r-Q/R
lemma f_deriv (M Q:ℝ){r:ℝ}(hr:r≠0):HasDerivAt (f M Q) (fp M Q r) r:=by
  unfold f fp;convert (((((hasDerivAt_id r).pow 2).sub_const 1).sub ((hasDerivAt_const r (2*M)).div (hasDerivAt_id r) hr)).sub ((hasDerivAt_const r (Q^2)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr))) using 1 <;> first | rfl | (simp only [Pi.pow_apply,id_eq] <;> field_simp [hr] <;> ring) | (field_simp [hr] <;> ring)
lemma fp_deriv (M Q:ℝ){r:ℝ}(hr:r≠0):HasDerivAt (fp M Q) (fpp M Q r) r:=by
  unfold fp fpp
  convert ((((hasDerivAt_id r).const_mul 2).add ((hasDerivAt_const r (2*M)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr))).add ((hasDerivAt_const r (2*Q^2)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero 3 hr))) using 1 <;> first | rfl | (simp only [Pi.pow_apply,id_eq] <;> field_simp [hr] <;> ring) | (field_simp [hr] <;> ring)
lemma A_deriv (Q R:ℝ){r:ℝ}(hr:r≠0):HasDerivAt (A Q R) (-Q/r^2) r:=by
  unfold A;convert (((hasDerivAt_const r Q).div (hasDerivAt_id r) hr).sub_const (Q/R)) using 1 <;> first | rfl | (simp only [Pi.pow_apply,id_eq] <;> field_simp [hr] <;> ring) | (field_simp [hr] <;> ring)
lemma maxwell_flux (Q R:ℝ){r:ℝ}(hr:0<r):r^2*deriv (A Q R) r= -Q:=by rw [(A_deriv Q R hr.ne').deriv];field_simp
lemma horizon_half {q:ℝ}(hq:0<q):1/2<h q:=by unfold h;apply (lt_div_iff₀ (by positivity)).2;linarith
lemma horizon_pos {q:ℝ}(hq:0<q):0<h q:=(by norm_num:(0:ℝ)<1/2).trans (horizon_half hq)
lemma zero_horizon {R:ℝ}(hR:0<R):f (charge R) (charge R) R=0:=by unfold f charge;field_simp;ring
lemma slope {R:ℝ}(hR:0<R):fp (charge R) (charge R) R=4*R-2:=by unfold fp charge;field_simp;ring
lemma exterior {R r:ℝ}(hR:1/2<R)(hr:R<r):0<f (charge R) (charge R) r:=by
  have h0:0<R:=by linarith
  have hr0:0<r:=h0.trans hr
  have fac:f (charge R) (charge R) r=((r-R)*(r+R-1))*(r^2+r+charge R)/r^2:=by unfold f charge;field_simp;ring
  have h1:0<r^2+r+charge R:=by unfold charge;nlinarith only [mul_pos (sub_pos.mpr hr) (show 0<r+R+1 by linarith),sq_pos_of_pos h0]
  rw [fac];exact div_pos (mul_pos (mul_pos (sub_pos.mpr hr) (by linarith)) h1) (sq_pos_of_pos hr0)
theorem smooth_replica {q:ℝ}(hq:0<q):
    f (charge (h q)) (charge (h q)) (h q)=0 ∧
    4*π/deriv (f (charge (h q)) (charge (h q))) (h q)=2*π*q ∧
    A (charge (h q)) (h q) (h q)=0 ∧ (2*π*q)*(-μ (h q))=π*(q-1):=by
  have hR:=horizon_pos hq
  refine ⟨zero_horizon hR,?_,sub_self _,?_⟩
  · rw [(f_deriv _ _ hR.ne').deriv,slope hR]
    have he:4*h q-2=2/q:=by unfold h;field_simp;ring
    rw [he];field_simp <;> norm_num
  · unfold μ h;field_simp;ring
lemma horizon_unique {q R:ℝ}(hq:0<q)(hR:1/2<R)(hβ:4*π/(4*R-2)=2*π*q):R=h q:=by
  have hh:0<4*R-2:=by linarith
  unfold h;apply (eq_div_iff (by positivity)).2
  have H:=(div_eq_iff hh.ne').mp hβ
  have h1:π*(R*(2*q)-(q+1))=0:=by linear_combination -H/4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left pi_ne_zero)
lemma conformal_map {θ:ℝ}(hs:0<sin θ)(hc:0<cos θ):
    let u:=Real.arsinh (cos θ/sin θ)
    sinh u=cos θ/sin θ ∧ cosh u=1/sin θ:=by
  dsimp only;rw [sinh_arsinh,cosh_arsinh];refine ⟨rfl,?_⟩
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity)];field_simp;nlinarith only [sin_sq_add_cos_sq θ]
end AdS4CFT3.Renyi
