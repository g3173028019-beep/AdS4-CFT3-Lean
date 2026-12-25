import AdS4CFT3.AnnularRTDominanceWindows

/-!
# Controlled thin-annulus limits before extremizing among saddles

After multiplying the action by a and dividing the width by a,
both integrands have non-singular limiting functions as a→0⁺.
A common dominated-convergence estimate is given directly in the
regular angular variable. These statements concern the actual shallow
connected branch, not a formal small-gap series without bounds.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def normalizedSpeed (a s : ℝ) := sqrt (ang a)*sin s^2/(sqrt (gapA a s)*sqrt (gapB a s))
def normalizedFinite (a s : ℝ) := -1/(sqrt (gapB a s)*(sqrt (gapA a s)+sqrt (gapB a s)))
def stripWidthMode (s : ℝ) := sin s^2/sqrt (1+sin s^2)
def stripAreaMode (s : ℝ) := 1/(sqrt (1+sin s^2)*(1+sqrt (1+sin s^2)))
def angularStripWidth := ∫s in (0:ℝ)..π/2,stripWidthMode s

theorem on_quarter_integral_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {F : α→ℝ→ℝ} {f : ℝ→ℝ}
    (meas : ∀ᶠ n in l,Measurable (F n))
    (bound : ∀ᶠ n in l,∀s∈Ioo (0:ℝ) (π/2),|F n s|≤1)
    (lim : ∀s∈Ioo (0:ℝ) (π/2),Tendsto (fun n=>F n s) l (𝓝 (f s))) :
    Tendsto (fun n=>(∫s in 0..π/2,F n s)) l (𝓝 (∫s in 0..π/2,f s)) := by
  let μ := volume.restrict (Ioo (0:ℝ) (π/2))
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=F) (f:=f) (fun _:ℝ=>(1:ℝ))
    (meas.mono (fun _ h=>h.aestronglyMeasurable))
    (bound.mono (fun n h=>by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s S; simpa only [Real.norm_eq_abs] using h s S))
    (by dsimp [μ]; simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s S; exact lim s S)
  simpa only [intervalIntegral.integral_of_le (show (0:ℝ)≤π/2 by positivity),integral_Ioc_eq_integral_Ioo] using H

theorem speed_normalization (a s : ℝ) : waistSpeed a s=a*normalizedSpeed a s := by unfold waistSpeed normalizedSpeed; ring
theorem area_normalization {a : ℝ} (ap : a≠0) (s : ℝ) : a*finiteSurface a s=normalizedFinite a s := by
  unfold finiteSurface normalizedFinite
  rw [show a*sqrt (gapB a s)*(sqrt (gapA a s)+sqrt (gapB a s))=a*(sqrt (gapB a s)*(sqrt (gapA a s)+sqrt (gapB a s))) by ring]
  rw [div_mul_eq_div_div]; field_simp [ap]

theorem normalizedSpeed_bound {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) : |normalizedSpeed a s|≤1 := by
  have H := speed_comparison (Ioo_subset_Icc_self A) s
  rw [speed_normalization] at H
  have z : 0≤normalizedSpeed a s := nonneg_of_mul_nonneg_right H.1 A.1
  rw [abs_of_nonneg z]
  exact ((mul_le_mul_iff_right₀ A.1).mp H.2).trans (sin_sq_le s)

theorem normalizedFinite_bound {a : ℝ} (A : a∈Icc (0:ℝ) 1) (s : ℝ) : |normalizedFinite a s|≤1 := by
  have B : 1≤sqrt (gapB a s) := by simpa using sqrt_le_sqrt (gapB_one A s)
  have S : 1≤sqrt (gapA a s)+sqrt (gapB a s) := B.trans (le_add_of_nonneg_left (sqrt_nonneg _))
  have D := one_le_mul_of_one_le_of_one_le B S
  unfold normalizedFinite; rw [abs_div,abs_of_nonneg (zero_le_one.trans D),abs_neg,abs_one]
  simpa only [one_div_one] using (one_div_le_one_div_of_le zero_lt_one D)

theorem scaled_cont_at_zero (s : ℝ) :
    ContinuousAt (fun a=>normalizedSpeed a s) 0 ∧ ContinuousAt (fun a=>normalizedFinite a s) 0 := by
  have ca : Continuous ang := continuous_const.sub (continuous_id.pow 2)
  have g : Continuous (fun a:ℝ=>gapA a s) := continuous_const.sub ((continuous_id.pow 2).mul continuous_const)
  have b : Continuous (fun a:ℝ=>gapB a s) := continuous_const.add (ca.mul continuous_const)
  have gp : 0<gapA 0 s := by simp [gapA]
  have bp : 0<gapB 0 s := by simp [gapB,ang]; positivity
  constructor
  · exact (ca.sqrt.mul continuous_const).continuousAt.div (g.sqrt.mul b.sqrt).continuousAt (mul_pos (sqrt_pos.mpr gp) (sqrt_pos.mpr bp)).ne'
  · exact continuousAt_const.div (b.sqrt.mul (g.sqrt.add b.sqrt)).continuousAt
      (mul_pos (sqrt_pos.mpr bp) (add_pos (sqrt_pos.mpr gp) (sqrt_pos.mpr bp))).ne'

theorem shallow_width_limit : Tendsto (fun a=>halfWidth a/a) (𝓝[>] (0:ℝ)) (𝓝 angularStripWidth) := by
  have near : ∀ᶠ a:ℝ in 𝓝[>] 0,a∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have H := on_quarter_integral_limit (F:=normalizedSpeed) (f:=stripWidthMode)
    (Eventually.of_forall (fun a=>by unfold normalizedSpeed gapA gapB; fun_prop))
    (near.mono (fun a A s _=>normalizedSpeed_bound A s)) (fun s _=>by
      have E : normalizedSpeed 0 s=stripWidthMode s := by simp [normalizedSpeed,stripWidthMode,gapA,gapB,ang]
      exact E ▸ ((scaled_cont_at_zero s).1.tendsto.mono_left nhdsWithin_le_nhds))
  apply H.congr'; filter_upwards [near] with a A
  unfold halfWidth; simp_rw [speed_normalization,intervalIntegral.integral_const_mul]; field_simp [A.1.ne']

theorem shallow_action_limit : Tendsto (fun a=>a*finiteHalfArea a) (𝓝[>] (0:ℝ))
    (𝓝 (-(∫s in 0..π/2,stripAreaMode s))) := by
  have near : ∀ᶠ a:ℝ in 𝓝[>] 0,a∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have H := on_quarter_integral_limit (F:=normalizedFinite) (f:=fun s=> -stripAreaMode s)
    (Eventually.of_forall (fun a=>by unfold normalizedFinite gapA gapB; fun_prop))
    (near.mono (fun a A s _=>normalizedFinite_bound (Ioo_subset_Icc_self A) s)) (fun s _=>by
      have E : normalizedFinite 0 s= -stripAreaMode s := by simp [normalizedFinite,stripAreaMode,gapA,gapB,ang,neg_div]
      exact E ▸ ((scaled_cont_at_zero s).2.tendsto.mono_left nhdsWithin_le_nhds))
  rw [intervalIntegral.integral_neg] at H; apply H.congr'
  filter_upwards [near] with a A
  change (∫s in 0..π/2,normalizedFinite a s)=a*finiteHalfArea a
  unfold finiteHalfArea
  simp_rw [←area_normalization A.1.ne',intervalIntegral.integral_const_mul]

#print axioms shallow_width_limit
#print axioms shallow_action_limit
end AdS4CFT3.AnnularRT
