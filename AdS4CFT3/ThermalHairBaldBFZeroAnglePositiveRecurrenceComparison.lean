import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Strict order of positive zero-balanced BF recurrence finite parts

For a fixed c≥1, increasing the positive Gauss product q
increases every recurrence multiplier. The ratio of the
two positive weighted sequences is monotone; its limit is
the ratio of their positive logarithmic coefficients.
Therefore normalized weights decrease, normalized finite
deficits increase, and the inverse logarithmic coefficient
strictly decreases. The finite-to-logarithmic response ratio
strictly decreases. This proof remains valid at the physical
unit-radius homogeneous angular value λ=0, since there
q=3/16>0. It does not assume the earlier positive-angular
Wronskian theorem extends automatically to λ=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter
open scoped Topology

def positiveBFRecurrenceDenominator (c:ℝ) (n:ℕ):ℝ:=
  ((n:ℝ)+1)*((n:ℝ)+1+c)

theorem positive_BF_recurrence_ratio_monotone
    {c q₁ q₂:ℝ} (cp:0<c) (q₁p:0<q₁) (qlt:q₁<q₂)
    {w v:ℕ→ℝ} (wp:∀n,0<w n) (vp:∀n,0<v n)
    (wstep:∀n,w (n+1)=w n*(1+q₁/positiveBFRecurrenceDenominator c n))
    (vstep:∀n,v (n+1)=v n*(1+q₂/positiveBFRecurrenceDenominator c n)):
    StrictMono (fun n=>v n/w n):=by
  apply strictMono_nat_of_lt_succ
  intro n
  have dp:0<positiveBFRecurrenceDenominator c n:=by unfold positiveBFRecurrenceDenominator;positivity
  have order:1+q₁/positiveBFRecurrenceDenominator c n < 1+q₂/positiveBFRecurrenceDenominator c n:=
    by linarith [div_lt_div_of_pos_right qlt dp]
  apply (div_lt_div_iff₀ (wp n) (wp (n+1))).mpr
  rw [wstep,vstep]
  calc v n*(w n*(1+q₁/positiveBFRecurrenceDenominator c n))=
      v n*w n*(1+q₁/positiveBFRecurrenceDenominator c n):=by ring
    _<v n*w n*(1+q₂/positiveBFRecurrenceDenominator c n):=mul_lt_mul_of_pos_left order (mul_pos (vp n) (wp n))
    _=v n*(1+q₂/positiveBFRecurrenceDenominator c n)*w n:=by ring

theorem positive_BF_recurrence_normalized_weights_order
    {c q₁ q₂ K₁ K₂:ℝ} (cp:0<c) (q₁p:0<q₁) (qlt:q₁<q₂)
    {w v:ℕ→ℝ} (wp:∀n,0<w n) (vp:∀n,0<v n)
    (wstep:∀n,w (n+1)=w n*(1+q₁/positiveBFRecurrenceDenominator c n))
    (vstep:∀n,v (n+1)=v n*(1+q₂/positiveBFRecurrenceDenominator c n))
    (K₁p:0<K₁) (K₂p:0<K₂) (W:Tendsto w atTop (𝓝 K₁)) (V:Tendsto v atTop (𝓝 K₂)):
    ∀n,v n/K₂≤w n/K₁:=by
  have mono:Monotone (fun n=>v n/w n):=(positive_BF_recurrence_ratio_monotone cp q₁p qlt wp vp wstep vstep).monotone
  have L:=V.div W K₁p.ne'
  intro n
  have e:v n/w n≤K₂/K₁:=ge_of_tendsto L ((eventually_ge_atTop n).mono fun m hm=>mono hm)
  have q: v n*K₁≤K₂*w n:=(div_le_div_iff₀ (wp n) K₁p).mp e
  exact (div_le_div_iff₀ K₂p K₁p).mpr (q.trans_eq (mul_comm K₂ (w n)))

theorem positive_BF_recurrence_log_coefficient_strict_order
    {c q₁ q₂ K₁ K₂:ℝ} (cp:0<c) (q₁p:0<q₁) (qlt:q₁<q₂)
    {w v:ℕ→ℝ} (wp:∀n,0<w n) (vp:∀n,0<v n)
    (w0:w 0=q₁/c) (v0:v 0=q₂/c)
    (wstep:∀n,w (n+1)=w n*(1+q₁/positiveBFRecurrenceDenominator c n))
    (vstep:∀n,v (n+1)=v n*(1+q₂/positiveBFRecurrenceDenominator c n))
    (K₁p:0<K₁) (K₂p:0<K₂) (W:Tendsto w atTop (𝓝 K₁)) (V:Tendsto v atTop (𝓝 K₂)):
    K₁<K₂:=by
  have order:=positive_BF_recurrence_normalized_weights_order cp q₁p qlt wp vp wstep vstep K₁p K₂p W V 0
  have lt:w 0<v 0:=by rw [w0,v0];exact div_lt_div_of_pos_right qlt cp
  by_contra! le
  have h:w 0/K₁<v 0/K₂:=(div_lt_div_of_pos_right lt K₁p).trans_le
    (div_le_div_of_nonneg_left (vp 0).le K₂p le)
  exact not_lt_of_ge order h

theorem positive_BF_recurrence_finite_ratio_order
    {c q₁ q₂ K₁ K₂ B₁ B₂:ℝ} (cp:0<c) (q₁p:0<q₁) (qlt:q₁<q₂)
    {w v:ℕ→ℝ} (wp:∀n,0<w n) (vp:∀n,0<v n)
    (w0:w 0=q₁/c) (v0:v 0=q₂/c)
    (wstep:∀n,w (n+1)=w n*(1+q₁/positiveBFRecurrenceDenominator c n))
    (vstep:∀n,v (n+1)=v n*(1+q₂/positiveBFRecurrenceDenominator c n))
    (K₁p:0<K₁) (K₂p:0<K₂) (W:Tendsto w atTop (𝓝 K₁)) (V:Tendsto v atTop (𝓝 K₂))
    (S₁:Summable (fun n:ℕ=>(1-w n/K₁)/((n:ℝ)+1)))
    (S₂:Summable (fun n:ℕ=>(1-v n/K₂)/((n:ℝ)+1)))
    (b₁:B₁/K₁=K₁⁻¹-(∑'n:ℕ,(1-w n/K₁)/((n:ℝ)+1)))
    (b₂:B₂/K₂=K₂⁻¹-(∑'n:ℕ,(1-v n/K₂)/((n:ℝ)+1))):
    B₂/K₂<B₁/K₁:=by
  have e:=positive_BF_recurrence_normalized_weights_order cp q₁p qlt wp vp wstep vstep K₁p K₂p W V
  have l:=positive_BF_recurrence_log_coefficient_strict_order cp q₁p qlt wp vp w0 v0 wstep vstep K₁p K₂p W V
  have d:(∑'n:ℕ,(1-w n/K₁)/((n:ℝ)+1))≤∑'n:ℕ,(1-v n/K₂)/((n:ℝ)+1):=
    S₁.tsum_le_tsum (fun n=>div_le_div_of_nonneg_right (sub_le_sub_left (e n) 1) (by positivity)) S₂
  rw [b₁,b₂]
  linarith [(inv_lt_inv₀ K₂p K₁p).mpr l]

#print axioms positive_BF_recurrence_normalized_weights_order
#print axioms positive_BF_recurrence_finite_ratio_order
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
