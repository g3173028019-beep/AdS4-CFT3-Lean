import AdS4CFT3.DiskBlackBraneCylinderFlow

/-!
# A sufficient UV footprint trace for the calibration wall flux

The normal's vertical component is at most one in the physical disk.
Consequently a signed footprint mismatch e at a horizontal cutoff δ
contributes at most δ⁻²∫ρ|e| dρ to the wall flux on each radial strip.
Any such weighted mismatch that is little-o(δ²) has zero residual wall
work. This is a trace criterion, not a claim that every competitor has
the required matching UV footprint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem local_vertical_wall_bound {M R x δ e : ℝ} (hM : 0≤M) (hr : 0<R) (hx : x∈Ioo (0:ℝ) R) :
    |e*verticalFlow M R x δ|≤(1/δ^2)*(x*|e|) := by
  have p := (leafNormalZ_pos hM hr hx).le
  have s := leaf_unit_normal hM hr hx
  have u : leafNormalZ M R x≤1 := by nlinarith only [s,sq_nonneg (leafNormalR M R x),sq_nonneg (leafNormalZ M R x-1)]
  have A : |e| *x*leafNormalZ M R x≤|e| *x := mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hx.1.le) u
  unfold verticalFlow
  rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg hx.1.le p) (by positivity))]
  calc _=(|e| *x*leafNormalZ M R x)*(1/δ^2) := by ring
       _≤(|e| *x)*(1/δ^2) := mul_le_mul_of_nonneg_right A (by positivity)
       _=_ := by ring

theorem radial_wall_flux_bound {M R a b δ : ℝ} (hM : 0≤M) (hr : 0<R) (ab : a≤b) (inside : Icc a b⊆Ioo (0:ℝ) R)
    (e : ℝ→ℝ) (F : IntervalIntegrable (fun x=>e x*verticalFlow M R x δ) volume a b)
    (W : IntervalIntegrable (fun x=>x*|e x|) volume a b) :
    |∫x in a..b,e x*verticalFlow M R x δ|≤(1/δ^2)*(∫x in a..b,x*|e x|) := by
  calc _ ≤ ∫x in a..b,|e x*verticalFlow M R x δ| := intervalIntegral.abs_integral_le_integral_abs ab
       _ ≤ ∫x in a..b,(1/δ^2)*(x*|e x|) := intervalIntegral.integral_mono_on ab F.abs (W.const_mul _)
         (fun x h=>local_vertical_wall_bound hM hr (inside h))
       _ = _ := intervalIntegral.integral_const_mul _ _

theorem uv_matching_wall_flux_vanishes {M R a b : ℝ} (hM : 0≤M) (hr : 0<R) (ab : a≤b) (inside : Icc a b⊆Ioo (0:ℝ) R)
    (e : ℝ→ℝ→ℝ)
    (I : ∀ᶠ δ in 𝓝[>] (0:ℝ),IntervalIntegrable (fun x=>e δ x*verticalFlow M R x δ) volume a b ∧
      IntervalIntegrable (fun x=>x*|e δ x|) volume a b)
    (trace : Tendsto (fun δ=>(1/δ^2)*(∫x in a..b,x*|e δ x|)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun δ=>(∫x in a..b,e δ x*verticalFlow M R x δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ trace
  filter_upwards [I] with δ h
  exact radial_wall_flux_bound hM hr ab inside (e δ) h.1 h.2

#print axioms uv_matching_wall_flux_vanishes
end AdS4CFT3.DiskThermal.BlackBrane
