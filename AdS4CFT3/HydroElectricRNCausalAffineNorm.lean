import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic
/-!
# Uniform coercivity of a perturbed positive real affine function on the causal half-plane
If p,q>0 are real and Re z≥0, then |p+qz|≥p and ≥q|z|.
Coefficients I,B sufficiently close to p,q preserve a
uniform positive lower bound for |I+Bz|, even for z
unbounded. This is the analytic estimate needed at the
ultraslow RN corner s/K², for which no finite limiting
ratio can be assumed.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

lemma causal_affine_square (p q:ℝ) (z:ℂ):
    ‖(p:ℂ)+(q:ℂ)*z‖^2=p^2+2*p*q*z.re+q^2*‖z‖^2:=by
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

lemma causal_affine_positive_bounds {p q:ℝ} (P:0<p) (Q:0<q) {z:ℂ} (Z:0≤z.re):
    p≤‖(p:ℂ)+(q:ℂ)*z‖ ∧ q*‖z‖≤‖(p:ℂ)+(q:ℂ)*z‖:=by
  have N:=causal_affine_square p q z
  have t:0≤2*p*q*z.re:=by positivity
  have v:0≤q^2*‖z‖^2:=by positivity
  have w:=norm_nonneg ((p:ℂ)+(q:ℂ)*z)
  constructor
  · have E:p^2≤‖(p:ℂ)+(q:ℂ)*z‖^2:=by linarith
    exact (sq_le_sq₀ P.le w).mp E
  · have E:(q*‖z‖)^2≤‖(p:ℂ)+(q:ℂ)*z‖^2:=by rw [mul_pow];linarith [sq_nonneg p]
    exact (sq_le_sq₀ (mul_nonneg Q.le (norm_nonneg _)) w).mp E

theorem perturbed_causal_affine_bound {p q:ℝ} (P:0<p) (Q:0<q)
    {I B z:ℂ} (Z:0≤z.re) (HI:‖I-(p:ℂ)‖≤p/4) (HB:‖B-(q:ℂ)‖≤q/4):
    (p+q*‖z‖)/4≤‖I+B*z‖:=by
  obtain ⟨A,C⟩:=causal_affine_positive_bounds P Q Z
  have E:(p:ℂ)+(q:ℂ)*z-(I+B*z)=((p:ℂ)-I)+((q:ℂ)-B)*z:=by ring
  have Err:‖(p:ℂ)+(q:ℂ)*z-(I+B*z)‖≤p/4+(q/4)*‖z‖:=by
    rw [E]
    calc
      _≤‖(p:ℂ)-I‖+‖((q:ℂ)-B)*z‖:=norm_add_le _ _
      _=‖I-(p:ℂ)‖+‖B-(q:ℂ)‖*‖z‖:=by rw [norm_mul,norm_sub_rev,norm_sub_rev (q:ℂ) B]
      _≤p/4+(q/4)*‖z‖:=add_le_add HI (mul_le_mul_of_nonneg_right HB (norm_nonneg _))
  have T:=norm_le_norm_add_norm_sub (I+B*z) ((p:ℂ)+(q:ℂ)*z)
  rw [norm_sub_rev] at T
  linarith

theorem causal_affine_inverse_eventually_bounded {ι:Type*} {l:Filter ι}
    {p q:ℝ} (P:0<p) (Q:0<q) {I B z U:ι→ℂ}
    (IL:Tendsto I l (𝓝 (p:ℂ))) (BL:Tendsto B l (𝓝 (q:ℂ))) (Z:∀ᶠ i in l,0≤(z i).re)
    {d:ℂ} (UL:Tendsto U l (𝓝 d)):
    (∀ᶠ i in l,I i+B i*z i≠0)∧
    ∀ᶠ i in l,‖U i/(I i+B i*z i)‖≤(‖d‖+1)/(p/4):=by
  have Inear:∀ᶠ i in l,‖I i-(p:ℂ)‖≤p/4:=by
    have T:=IL.eventually (Metric.ball_mem_nhds (p:ℂ) (show 0<p/4 by positivity))
    filter_upwards [T] with i H
    exact (show ‖I i-(p:ℂ)‖<p/4 by simpa [Metric.mem_ball,dist_eq_norm] using H).le
  have Bnear:∀ᶠ i in l,‖B i-(q:ℂ)‖≤q/4:=by
    have T:=BL.eventually (Metric.ball_mem_nhds (q:ℂ) (show 0<q/4 by positivity))
    filter_upwards [T] with i H
    exact (show ‖B i-(q:ℂ)‖<q/4 by simpa [Metric.mem_ball,dist_eq_norm] using H).le
  have Ubound:∀ᶠ i in l,‖U i‖≤‖d‖+1:=by
    have T:=UL.eventually (Metric.ball_mem_nhds d zero_lt_one)
    filter_upwards [T] with i H
    have E:‖U i-d‖<1:=by simpa [Metric.mem_ball,dist_eq_norm] using H
    have W:=norm_le_norm_add_norm_sub d (U i)
    rw [norm_sub_rev] at W
    linarith
  have Lower:∀ᶠ i in l,p/4≤‖I i+B i*z i‖:=by
    filter_upwards [Inear,Bnear,Z] with i A B' C
    have H:=perturbed_causal_affine_bound P Q C A B'
    have W:0≤q*‖z i‖:=by positivity
    linarith
  constructor
  · filter_upwards [Lower] with i H
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) H)
  · filter_upwards [Lower,Ubound] with i A B'
    rw [norm_div]
    exact div_le_div_of_nonneg_right B' (norm_nonneg _)|>.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) A)

end AdS4CFT3.Planar.Hydro.FiniteKStability
