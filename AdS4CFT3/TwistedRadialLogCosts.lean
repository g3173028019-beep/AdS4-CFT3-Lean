import AdS4CFT3.TwistedRadialTreeLower
/-!
# Subleading determinant from diameter and a single diagonal cost

The exponential path cost is divided by N^(3/2), rather than multiplied
by the rank before taking the logarithm. The lower and upper hypotheses
are separated: no minimum spacing is needed for the lower half. This
can be combined with a different upper estimate without repeating the
microscopic lower-bound argument.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Filter
open scoped Topology

def sizeScale (n : ℕ) : ℝ := (n:ℝ)*Real.sqrt n

theorem scale_pos {n : ℕ} (hn : 0<n) : 0<sizeScale n := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  exact mul_pos h (Real.sqrt_pos.mpr h)

theorem log_root_decay :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
  have lim : Tendsto (fun t : ℝ => Real.log t/Real.sqrt t) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  exact lim.comp tendsto_natCast_atTop_atTop

theorem const_root_decay (a : ℝ) :
    Tendsto (fun n : ℕ => a/Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem nlog_cost (a b : ℝ) :
    Tendsto (fun n : ℕ => (a*(n:ℝ)+b*(n:ℝ)*Real.log n)/sizeScale n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => a/Real.sqrt n+b*(Real.log n/Real.sqrt n))
      atTop (𝓝 0) := by simpa using (const_root_decay a).add (log_root_decay.const_mul b)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold sizeScale
  field_simp

theorem tree_log_lower (f span storage : ℕ→ℝ) {c : ℝ} (hc : 0<c)
    (pos : ∀ᶠ n : ℕ in atTop,0<storage n)
    (tree : ∀ᶠ n : ℕ in atTop,c^n*Real.exp (-(span n))/(storage n)≤f n) :
    ∀ᶠ n : ℕ in atTop, Real.log c/Real.sqrt n -
      span n/sizeScale n-Real.log (storage n)/sizeScale n ≤ Real.log (f n)/sizeScale n := by
  filter_upwards [pos,tree,eventually_gt_atTop 0] with n ps b npos
  have base : 0<c^n*Real.exp (-(span n))/storage n := by positivity
  have logb := Real.log_le_log base b
  rw [Real.log_div (mul_pos (pow_pos hc _) (Real.exp_pos _)).ne' ps.ne',
    Real.log_mul (pow_ne_zero n hc.ne') (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at logb
  have nr : (n:ℝ)≠0 := by exact_mod_cast npos.ne'
  apply (le_div_iff₀ (scale_pos npos)).mpr
  convert logb using 1 <;> dsimp [sizeScale] <;> field_simp <;> ring

theorem spectral_log_upper (f U : ℕ→ℝ)
    (pos : ∀ᶠ n : ℕ in atTop,0<f n ∧ 0<U n)
    (upper : ∀ᶠ n : ℕ in atTop,f n≤(U n)^n) :
    ∀ᶠ n : ℕ in atTop, Real.log (f n)/sizeScale n ≤ Real.log (U n)/Real.sqrt n := by
  filter_upwards [pos,upper,eventually_gt_atTop 0] with n p up hn
  have logu := Real.log_le_log p.1 up
  rw [Real.log_pow] at logu
  have nr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  apply (div_le_iff₀ (scale_pos hn)).mpr
  convert logu using 1 <;> dsimp [sizeScale] <;> field_simp <;> ring

/-- Exact rate separation. For example, logarithmic microscopic gaps
and radii of size O(N log N) are both allowed on the lower side. -/
theorem subleading_of_costs (f span storage U : ℕ→ℝ) {c : ℝ} (hc : 0<c)
    (posD : ∀ᶠ n : ℕ in atTop,0<storage n) (posU : ∀ᶠ n : ℕ in atTop,0<U n)
    (tree : ∀ᶠ n : ℕ in atTop,c^n*Real.exp (-(span n))/storage n≤f n)
    (upper : ∀ᶠ n : ℕ in atTop,f n≤(U n)^n)
    (smallSpan : Tendsto (fun n=>span n/sizeScale n) atTop (𝓝 0))
    (smallD : Tendsto (fun n=>Real.log (storage n)/sizeScale n) atTop (𝓝 0))
    (smallU : Tendsto (fun n=>Real.log (U n)/Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n=>Real.log (f n)/sizeScale n) atTop (𝓝 0) := by
  have pos : ∀ᶠ n : ℕ in atTop,0<f n ∧ 0<U n := by
    filter_upwards [posD,posU,tree] with n pd pu h
    exact ⟨(div_pos (mul_pos (pow_pos hc _) (Real.exp_pos _)) pd).trans_le h,pu⟩
  have smallLow : Tendsto (fun n : ℕ => Real.log c/Real.sqrt n -
      span n/sizeScale n-Real.log (storage n)/sizeScale n) atTop (𝓝 0) := by
    simpa using ((const_root_decay (Real.log c)).sub smallSpan).sub smallD
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' smallLow smallU
    (tree_log_lower f span storage hc posD tree) (spectral_log_upper f U pos upper)

theorem cost_of_nlog_upper (f : ℕ→ℝ) {a b : ℝ}
    (lo : ∀ᶠ n : ℕ in atTop,0≤f n) (up : ∀ᶠ n : ℕ in atTop,
      f n≤a*(n:ℝ)+b*(n:ℝ)*Real.log n) :
    Tendsto (fun n => f n/sizeScale n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (nlog_cost a b)
  · filter_upwards [lo,eventually_gt_atTop 0] with n h hn
    exact div_nonneg h (scale_pos hn).le
  · filter_upwards [up,eventually_gt_atTop 0] with n h hn
    exact div_le_div_of_nonneg_right h (scale_pos hn).le

#print axioms subleading_of_costs
#print axioms cost_of_nlog_upper
end AdS4CFT3.Twisted.RadialPinning
