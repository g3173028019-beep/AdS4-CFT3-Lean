import AdS4CFT3.ScalarKernelMass
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Separated-point response. Local contact terms are intentionally excluded.
All constants refer to a unit bulk quadratic action and unit AdS radius. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Classical bulk field for a scalar source; its z^(Δ−3) trace is precisely
the normalized peak of ScalarBoundaryTrace. -/
def sourcedField (d : ℝ) (f : E3 → ℝ) (x : E3) (z : ℝ) : ℝ :=
  (∫ y : E3, scalarBulkKernel d z x y * f y)/kernelMass d

/-- This combination cancels the leading z^(3−Δ) source power. At separated
insertions all local derivative counterterms vanish as well. The canonical
momentum here uses the sign z∂z, not the outward-normal sign. -/
def subtractedRadialResponse (d : ℝ) (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (z*deriv φ z-(3-d)*φ z)/z^d

private def R (ε : ℝ) (x y : E3) := max ε (dist x y)
private def D (ε : ℝ) (x : E3) (z : ℝ) (y : E3) := (R ε x y)^2+z^2
private def W (d ε : ℝ) (x : E3) (f : E3 → ℝ) (z : ℝ) (y : E3) := (D ε x z y)^(-d)*f y
private def W' (d ε : ℝ) (x : E3) (f : E3 → ℝ) (z : ℝ) (y : E3) :=
  (-d)*(D ε x z y)^(-d-1)*(2*z)*f y
private def amplitude (d ε : ℝ) (x : E3) (f : E3 → ℝ) (z : ℝ) :=
  ∫ y : E3, W d ε x f z y

private theorem D_lower {ε : ℝ} (hε : 0 < ε) (x y : E3) (z : ℝ) :
    ε^2 ≤ D ε x z y := by
  have h : ε ≤ R ε x y := le_max_left _ _
  have hsq : ε^2 ≤ (R ε x y)^2 := by gcongr
  exact le_trans hsq (le_add_of_nonneg_right (sq_nonneg _))

private theorem D_pos {ε : ℝ} (hε : 0 < ε) (x y : E3) (z : ℝ) :
    0 < D ε x z y := lt_of_lt_of_le (sq_pos_of_pos hε) (D_lower hε x y z)

private theorem W_has {ε : ℝ} (hε : 0 < ε) (d : ℝ) (x : E3) (f : E3 → ℝ) (z : ℝ) (y : E3) :
    HasDerivAt (fun s => W d ε x f s y) (W' d ε x f z y) z := by
  have hD : HasDerivAt (fun s : ℝ => D ε x s y) (2*z) z := by
    apply ((hasDerivAt_const z ((R ε x y)^2)).add (hasDerivAt_pow 2 z)).congr_deriv
    norm_num
  exact ((Real.hasDerivAt_rpow_const (x := D ε x z y) (p := -d)
    (Or.inl (D_pos hε x y z).ne')).comp z hD).mul_const (f y)

private theorem W_meas {f : E3 → ℝ} (hf : Integrable f) (d ε z : ℝ) (x : E3) :
    AEStronglyMeasurable (W d ε x f z) volume := by
  apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
  apply Measurable.aestronglyMeasurable
  dsimp [D, R]
  fun_prop

private theorem W'_meas {f : E3 → ℝ} (hf : Integrable f) (d ε z : ℝ) (x : E3) :
    AEStronglyMeasurable (W' d ε x f z) volume := by
  apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
  apply Measurable.aestronglyMeasurable
  dsimp [D, R]
  fun_prop

private theorem W_int {f : E3 → ℝ} (hf : Integrable f) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x : E3) (z : ℝ) : Integrable (W d ε x f z) := by
  apply (hf.norm.const_mul ((ε^2)^(-d))).mono' (W_meas hf d ε z x)
  refine Eventually.of_forall (fun y => ?_)
  rw [W, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (D_pos hε x y z).le _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (D_lower hε x y z) (by linarith)) (norm_nonneg _)

private theorem W'_bound {d ε z : ℝ} (hd : 0 < d) (hε : 0 < ε) (hz : |z| < 1)
    (x y : E3) (f : E3 → ℝ) :
    ‖W' d ε x f z y‖ ≤ (d*(ε^2)^(-d-1)*2)*‖f y‖ := by
  have hp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (D_lower hε x y z)
    (show -d-1 ≤ 0 by linarith)
  simp only [W', norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd,
    abs_of_nonneg (Real.rpow_nonneg (D_pos hε x y z).le _), abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ d*(ε^2)^(-d-1)*(2*1)*|f y| := by gcongr <;> first | exact hp | exact hz.le
    _ = _ := by ring

private theorem amp_derivative {d ε z : ℝ} (hd : 0 < d) (hε : 0 < ε) (hz : |z| < 1)
    (x : E3) {f : E3 → ℝ} (hf : Integrable f) :
    HasDerivAt (amplitude d ε x f) (∫ y, W' d ε x f z y) z := by
  rcases abs_lt.mp hz with ⟨hz1,hz2⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E3)) (F := W d ε x f) (F' := W' d ε x f)
    (bound := fun y => (d*(ε^2)^(-d-1)*2)*‖f y‖)
    (Ioo_mem_nhds hz1 hz2) (Eventually.of_forall (fun t => W_meas hf d ε t x))
    (W_int hf hd hε x z) (W'_meas hf d ε z x)
    (Eventually.of_forall (fun y t ht => W'_bound hd hε (abs_lt.mpr ht) x y f))
    (hf.norm.const_mul _) (Eventually.of_forall (fun y t _ => W_has hε d x f t y))).2

private theorem amp_deriv_tendsto_zero {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x : E3) {f : E3 → ℝ} (hf : Integrable f) :
    Tendsto (deriv (amplitude d ε x f)) (𝓝 0) (𝓝 0) := by
  have hu : ∀ᶠ z : ℝ in 𝓝 0, |z| < 1 := by
    exact (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  have heq : deriv (amplitude d ε x f) =ᶠ[𝓝 0] fun z => ∫ y, W' d ε x f z y := by
    filter_upwards [hu] with z hz using (amp_derivative hd hε hz x hf).deriv
  apply (tendsto_congr' heq).2
  have hc (y : E3) : Continuous (fun z : ℝ => W' d ε x f z y) := by
    have hD : Continuous (fun z : ℝ => D ε x z y) := by dsimp [D]; fun_prop
    exact ((continuous_const.mul (hD.rpow_const (fun z => Or.inl (D_pos hε x y z).ne'))).mul
      (continuous_const.mul continuous_id)).mul continuous_const
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure E3)) (l := 𝓝 (0:ℝ)) (F := W' d ε x f)
    (f := W' d ε x f 0) (fun y => (d*(ε^2)^(-d-1)*2)*‖f y‖)
    (Eventually.of_forall (fun z => W'_meas hf d ε z x))
    (hu.mono (fun z hz => Eventually.of_forall (fun y => W'_bound hd hε hz x y f)))
    (hf.norm.const_mul _) (Eventually.of_forall (fun y => (hc y).continuousAt.tendsto))
  simpa [W'] using H

private theorem field_factor {d ε z : ℝ} (hz : 0 < z) (x : E3) (f : E3 → ℝ)
    (hsep : ∀ y : E3, dist x y < ε → f y = 0) :
    sourcedField d f x z = z^d * amplitude d ε x f z / kernelMass d := by
  unfold sourcedField amplitude
  rw [←integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  by_cases hy : dist x y < ε
  · simp [W, hsep y hy]
  · have hden : 0 < dist x y^2+z^2 := by positivity
    change scalarBulkKernel d z x y*f y = z^d * W d ε x f z y
    rw [scalarBulkKernel_formula d hz, Real.div_rpow hz.le hden.le]
    simp only [W, D, R, max_eq_right (le_of_not_gt hy), Real.rpow_neg hden.le, div_eq_mul_inv]
    ring

/-- At an observation point separated by a positive distance from the source,
the *derivative of the actually smeared bulk field* gives the canonical
2-point response (2Δ−3)CΔ|x−y|^{-2Δ}. Derivatives and limits pass through
the integral by proved bounds. The statement intentionally does not prescribe
contact terms at coincident insertions. -/
theorem separated_source_response {d ε : ℝ} (hd : 3/2 < d) (hε : 0 < ε)
    (x : E3) {f : E3 → ℝ} (hf : Integrable f)
    (hsep : ∀ y : E3, dist x y < ε → f y = 0) :
    Tendsto (subtractedRadialResponse d (sourcedField d f x)) (𝓝[>] 0)
      (𝓝 (((2*d-3)/kernelMass d) * ∫ y : E3, (dist x y)^(-(2*d))*f y)) := by
  have hdp : 0 < d := by linarith
  let u := amplitude d ε x f
  have hu0 : HasDerivAt u (∫ y, W' d ε x f 0 y) 0 := amp_derivative hdp hε (by norm_num) x hf
  have hu' : Tendsto (deriv u) (𝓝 0) (𝓝 0) := amp_deriv_tendsto_zero hdp hε x hf
  have hv0 : u 0 = ∫ y : E3, (dist x y)^(-(2*d))*f y := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun y => ?_)
    by_cases hy : dist x y < ε
    · simp [W, hsep y hy]
    · change (((max ε (dist x y))^2 + 0^2)^(-d))*f y = _
      simp only [max_eq_right (le_of_not_gt hy), zero_pow (by decide : 2 ≠ 0), add_zero]
      rw [show -(2*d)=(2 : ℝ)*(-d) by ring, Real.rpow_mul dist_nonneg]
      norm_num
  have hform : subtractedRadialResponse d (sourcedField d f x)
      =ᶠ[𝓝[>] (0:ℝ)] fun z => ((2*d-3)*u z+z*deriv u z)/kernelMass d := by
    have hsv : ∀ᶠ z : ℝ in 𝓝[>] 0, |z| < 1 := Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hsv] with z hz hsmall
    have hz' : 0 < z := hz
    have he : sourcedField d f x =ᶠ[𝓝 z] fun t => t^d*u t/kernelMass d := by
      filter_upwards [lt_mem_nhds hz'] with t ht using field_factor ht x f hsep
    have huv : DifferentiableAt ℝ u z := (amp_derivative hdp hε hsmall x hf).differentiableAt
    have hder := ((Real.hasDerivAt_rpow_const (p := d) (Or.inl hz'.ne')).mul huv.hasDerivAt).div_const (kernelMass d)
    change (z * deriv (sourcedField d f x) z - (3-d)*sourcedField d f x z)/z^d = _
    rw [he.deriv_eq, he.self_of_nhds]
    rw [show deriv (fun t => t^d*u t/kernelMass d) z =
      (d*z^(d-1)*u z+z^d*deriv u z)/kernelMass d from hder.deriv,
      Real.rpow_sub hz' d 1, Real.rpow_one]
    have hp := (Real.rpow_pos_of_pos hz' d).ne'
    have hm := (kernelMass_pos hd).ne'
    field_simp
    <;> ring
  apply (tendsto_congr' hform).2
  have H := ((hu0.continuousAt.tendsto.const_mul (2*d-3)).add
    ((tendsto_id (x := 𝓝 (0:ℝ))).mul hu')).div_const (kernelMass d)
  rw [←hv0, div_mul_eq_mul_div]
  simpa only [id_eq, zero_mul, add_zero] using H.mono_left nhdsWithin_le_nhds

#print axioms separated_source_response
end
end AdS4CFT3.Scalar
