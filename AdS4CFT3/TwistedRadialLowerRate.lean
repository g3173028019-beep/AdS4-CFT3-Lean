import AdS4CFT3.TwistedRadialLogCosts
/-!
# One-sided radial free-energy rates

A determinant may be positive or negative on the logarithmic scale
even when its matrix is positive. These lemmas separate an honest
lower asymptotic bound from the additional upper input that would be
needed to prove an actual limit.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Filter
open scoped Topology

def noNegativeRate (f : ℕ→ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,-ε≤Real.log (f n)/sizeScale n

theorem const_size_decay (a : ℝ) :
    Tendsto (fun n : ℕ => a/sizeScale n) atTop (𝓝 0) := by
  have c := const_root_decay a
  have n : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [sizeScale,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using c.mul n

theorem affine_size_decay (a b : ℝ) :
    Tendsto (fun n : ℕ => (a*(n:ℝ)+b)/sizeScale n) atTop (𝓝 0) := by
  have c := (const_root_decay a).add (const_size_decay b)
  apply (by simpa using c : Tendsto (fun n : ℕ => a/Real.sqrt n+b/sizeScale n) atTop (𝓝 0)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  dsimp [sizeScale]
  field_simp

theorem log_linear_storage {P : ℝ} (hP : 0<P) :
    Tendsto (fun n : ℕ => Real.log (P*((n:ℝ)+1))/sizeScale n) atTop (𝓝 0) := by
  have term : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/sizeScale n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (affine_size_decay 1 0)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply div_nonneg _ (scale_pos hn).le
      apply Real.log_nonneg
      linarith [Nat.cast_nonneg n (α:=ℝ)]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply div_le_div_of_nonneg_right _ (scale_pos hn).le
      linarith only [Real.log_le_sub_one_of_pos (show 0<(n:ℝ)+1 by positivity)]
  have sum := (const_size_decay (Real.log P)).add term
  apply (by simpa using sum : Tendsto (fun n : ℕ => Real.log P/sizeScale n+
      Real.log ((n:ℝ)+1)/sizeScale n) atTop (𝓝 0)).congr
  intro n
  rw [Real.log_mul hP.ne' (by positivity : (n:ℝ)+1≠0),add_div]

theorem no_negative_of_tree (f span : ℕ→ℝ) {c P : ℝ} (hc : 0<c) (hP : 0<P)
    (tree : ∀ᶠ n : ℕ in atTop,c^n*Real.exp (-(span n))/(P*((n:ℝ)+1))≤f n)
    (smallSpan : Tendsto (fun n => span n/sizeScale n) atTop (𝓝 0)) :
    noNegativeRate f := by
  have ph : ∀ᶠ n : ℕ in atTop,0<P*((n:ℝ)+1) :=
    Eventually.of_forall fun n => mul_pos hP (by positivity)
  have le := tree_log_lower f span _ hc ph tree
  have lim : Tendsto (fun n : ℕ => Real.log c/Real.sqrt n -
      span n/sizeScale n-Real.log (P*((n:ℝ)+1))/sizeScale n) atTop (𝓝 0) := by
    simpa using ((const_root_decay (Real.log c)).sub smallSpan).sub (log_linear_storage hP)
  intro ε he
  filter_upwards [lim.eventually_const_lt (by linarith : -ε<(0:ℝ)),le] with n h b
  exact h.le.trans b

theorem complete_rate_of_upper (f U : ℕ→ℝ) (low : noNegativeRate f)
    (pos : ∀ᶠ n : ℕ in atTop,0<f n ∧ 0<U n)
    (upper : ∀ᶠ n : ℕ in atTop,f n≤(U n)^n)
    (small : Tendsto (fun n=>Real.log (U n)/Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n=>Real.log (f n)/sizeScale n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have half : 0<ε/2 := half_pos ep
  filter_upwards [low (ε/2) half,(spectral_log_upper f U pos upper),small.eventually_lt_const ep]
    with n l u h
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [l,ep],u.trans_lt h⟩

#print axioms no_negative_of_tree
#print axioms complete_rate_of_upper
end AdS4CFT3.Twisted.RadialPinning
