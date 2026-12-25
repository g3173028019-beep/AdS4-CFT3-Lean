import AdS4CFT3.DistantDiskFLMDiracRadialPolynomial

/-!
# Exact UV source normalization for each integer-mass regular spinor

The polynomial chiral factors have leading Laurent coefficients
determined by the odd double-factorial recursion c₀=1,
c_{m+1}=(2m+1)c_m. This controls the actual regular radial solution
at z→0+, including the physical AdS source power z^(3/2−m).
No finite large-argument substitution for the Bessel coefficient
enters the limit.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

def leading : ℕ→ℝ
  | 0=>1
  | m+1=>(2*(m:ℝ)+1)*leading m
def firstLeading (m : ℕ) : ℝ := if m=0 then 1 else 0

theorem leading_positive (m : ℕ) : 0<leading m := by
  induction m with
  | zero => norm_num [leading]
  | succ m IH=>exact mul_pos (by positivity) IH

theorem polynomial_UV (m : ℕ) :
    Tendsto (fun v:ℝ=>(polyn m v).1/v^m) atTop (𝓝 (firstLeading m)) ∧
    Tendsto (fun v:ℝ=>(polyn m v).2/v^m) atTop (𝓝 (leading m)) := by
  induction m with
  | zero => simp [polyn,firstLeading,leading]
  | succ n IH =>
    have A:=(IH.2.mul tendsto_inv_atTop_zero); rw [mul_zero] at A
    have B:=(IH.1.mul tendsto_inv_atTop_zero).add (IH.2.const_mul (2*(n:ℝ)+1))
    rw [mul_zero,zero_add] at B
    constructor
    · rw [show firstLeading (n+1)=0 by simp [firstLeading]]
      apply A.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with v V
      simp only [polyn,pow_succ]; field_simp [V.ne'] <;> ring
    · change Tendsto _ atTop (𝓝 ((2*(n:ℝ)+1)*leading n))
      apply B.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with v V
      simp only [polyn,pow_succ]; field_simp [V.ne'] <;> ring

theorem v_tends_infinity {p : ℝ} (P : 0<p) :
    Tendsto (fun z:ℝ=>1/(p*z)) (𝓝[>] (0:ℝ)) atTop := by
  have H : Tendsto (fun z:ℝ=>p⁻¹*z⁻¹) (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_const_mul_atTop_of_pos (inv_pos.mpr P)).2 tendsto_inv_nhdsGT_zero
  apply H.congr; intro z; simp [div_eq_mul_inv,mul_inv_rev]; ring

theorem actual_source_limit {p : ℝ} (P : 0<p) (m : ℕ) :
    Tendsto (fun z:ℝ=>z^m*(decaying p m).g z) (𝓝[>] (0:ℝ)) (𝓝 (-leading m/p^m)) := by
  have H:=(polynomial_UV m).2.comp (v_tends_infinity P)
  have E : Tendsto (fun z:ℝ=>exp (-p*z)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have H : Continuous (fun z:ℝ=>exp (-p*z)) := Real.continuous_exp.comp (continuous_id.const_mul (-p))
    simpa using (H.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have D:=(E.neg.mul H).div_const (p^m)
  simp only [neg_mul,one_mul] at D
  apply D.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [(decaying_exact p z m).2]; simp only [Function.comp_apply,div_pow,one_pow]
  field_simp [P.ne',Z.ne',exp_ne_zero] <;> ring

theorem opposite_chirality_subleading {p : ℝ} (P : 0<p) {m : ℕ} (M : 0<m) :
    Tendsto (fun z:ℝ=>z^m*(decaying p m).f z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H:=(polynomial_UV m).1.comp (v_tends_infinity P)
  rw [firstLeading,if_neg M.ne'] at H
  have E : Tendsto (fun z:ℝ=>exp (-p*z)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have H : Continuous (fun z:ℝ=>exp (-p*z)) := Real.continuous_exp.comp (continuous_id.const_mul (-p))
    simpa using (H.continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have D:=(E.mul H).div_const (p^m); simp only [mul_zero,zero_div] at D
  apply D.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [(decaying_exact p z m).1]; simp only [Function.comp_apply,div_pow,one_pow]
  field_simp [P.ne',Z.ne'] <;> ring

theorem source_ne_zero {p : ℝ} (P : 0<p) (m : ℕ) : -leading m/p^m≠0 :=
  div_ne_zero (neg_ne_zero.mpr (leading_positive m).ne') (pow_ne_zero _ P.ne')

#print axioms polynomial_UV
#print axioms actual_source_limit
#print axioms opposite_chirality_subleading
end AdS4CFT3.DistantDiskFLM.DiracRadial
