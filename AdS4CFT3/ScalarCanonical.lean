import AdS4CFT3.ScalarFractional

/-! The renormalized *actual radial momentum* of the bulk solution at arbitrary
boundary positions, including coincident insertions, in the open BF window. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT MeasureTheory Filter Set
open scoped Topology
noncomputable section

private def amp (d : ℝ) (f : E3 → ℝ) (x : E3) (z : ℝ) :=
  (1/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d z f x v

private def responseDiff (d : ℝ) (f : E3 → ℝ) (x : E3) (z : ℝ) (v : E3) :=
  (-d)*(2*z/(‖v‖^2+z^2))*fractionalDensity d z f x v

private theorem diffDensity {d z : ℝ} (hz : 0<z) (x v : E3) (f : E3 → ℝ) :
    HasDerivAt (fun t => fractionalDensity d t f x v) (responseDiff d f x z v) z := by
  have hpos : 0<‖v‖^2+z^2 := by positivity
  have hden : HasDerivAt (fun t : ℝ => ‖v‖^2+t^2) (2*z) z := by
    apply ((hasDerivAt_const z (‖v‖^2)).add (hasDerivAt_pow 2 z)).congr_deriv
    norm_num
  apply (((Real.hasDerivAt_rpow_const (p := -d) (Or.inl hpos.ne')).comp z hden).mul_const
    (symmetricIncrement f x v)).congr_deriv
  unfold responseDiff fractionalDensity
  rw [Real.rpow_sub hpos (-d) 1, Real.rpow_one]; ring

private theorem Fmeas (d z : ℝ) (x : E3) {f : E3 → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (fractionalDensity d z f x) volume := by
  apply Measurable.aestronglyMeasurable; unfold fractionalDensity symmetricIncrement; fun_prop

private theorem Dmeas (d z : ℝ) (x : E3) {f : E3 → ℝ} (hf : Continuous f) :
    AEStronglyMeasurable (responseDiff d f x z) volume := by
  apply Measurable.aestronglyMeasurable; unfold responseDiff fractionalDensity symmetricIncrement; fun_prop

private theorem diff_bound {d z : ℝ} (hd : 3/2<d) (hz : 0<z) (x v : E3) (f : E3 → ℝ) :
    ‖responseDiff d f x z v‖ ≤ (2*d/z)*‖fractionalDensity d 0 f x v‖ := by
  have hd0 : 0<d := by linarith
  have hpos : 0<‖v‖^2+z^2 := by positivity
  have ht : 2*z/(‖v‖^2+z^2) ≤ 2/z := (div_le_div_iff₀ hpos hz).2 (by nlinarith [sq_nonneg ‖v‖])
  have hratio0 : 0≤2*z/(‖v‖^2+z^2) := by positivity
  simp only [responseDiff, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd0,
    abs_of_nonneg hratio0]
  rw [show 2*d/z=d*(2/z) by ring]
  apply mul_le_mul (mul_le_mul_of_nonneg_left ht hd0.le) (fractionalDensity_bound hd x f z v)
    (abs_nonneg _) (by positivity)

private theorem amp_derivative_at {d z : ℝ} (hd : 3/2<d) (hz : 0<z) (x : E3)
    {f : E3 → ℝ} (hf : Continuous f) (hi : Integrable (fractionalDensity d 0 f x)) :
    HasDerivAt (amp d f x) ((1/(2*kernelMass d)) * ∫ v, responseDiff d f x z v) z := by
  apply HasDerivAt.const_mul (1/(2*kernelMass d))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E3)) (F := fun t v => fractionalDensity d t f x v) (F' := responseDiff d f x)
    (bound := fun v : E3 => (4*d/z)*‖fractionalDensity d 0 f x v‖)
    (Ioi_mem_nhds (show z/2<z by linarith))
    (Eventually.of_forall (fun t => Fmeas d t x hf))
    (hi.norm.mono' (Fmeas d z x hf) (Eventually.of_forall (fractionalDensity_bound hd x f z)))
    (Dmeas d z x hf) ?_ (hi.norm.const_mul _) ?_).2
  · refine Eventually.of_forall (fun v t ht => ?_)
    change z/2 < t at ht
    have hp : 0<t := lt_trans (half_pos hz) ht
    have hratio : 2*d/t ≤ 4*d/z := (div_le_div_iff₀ hp hz).2 (by nlinarith [mul_pos (show 0<d by linarith) (sub_pos.mpr ht)])
    exact (diff_bound hd hp x v f).trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
  · exact Eventually.of_forall (fun v t ht => diffDensity (lt_trans (half_pos hz) ht) x v f)

private theorem amp_euler_tendsto {d : ℝ} (hd : 3/2<d) (x : E3) {f : E3 → ℝ}
    (hf : Continuous f) (hi : Integrable (fractionalDensity d 0 f x)) :
    Tendsto (fun z : ℝ => z*deriv (amp d f x) z) (𝓝[>] 0) (𝓝 0) := by
  have hlim (v : E3) : Tendsto (fun z : ℝ => z*responseDiff d f x z v) (𝓝[>] 0) (𝓝 0) := by
    by_cases hv : v=0
    · simp [hv, responseDiff, fractionalDensity, symmetricIncrement, show f x+f x-2*f x=0 by ring]
    · have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
      have hden : Continuous (fun z : ℝ => ‖v‖^2+z^2) := continuous_const.add (continuous_id.pow 2)
      have hnn (z : ℝ) : ‖v‖^2+z^2 ≠ 0 := by positivity
      have hc : Continuous (fun z : ℝ => z*responseDiff d f x z v) :=
        continuous_id.mul ((continuous_const.mul ((continuous_const.mul continuous_id).div hden hnn)).mul
        ((hden.rpow_const (fun z => Or.inl (hnn z))).mul continuous_const))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure E3)) (l := 𝓝[>] (0:ℝ)) (F := fun z v => z*responseDiff d f x z v)
    (f := fun _ => (0:ℝ)) (fun v => 2*d*‖fractionalDensity d 0 f x v‖)
    (Eventually.of_forall (fun z => (Dmeas d z x hf).const_mul z)) (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hp : 0<z := hz
      refine Eventually.of_forall (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg hp.le]
      calc
        _ ≤ z*((2*d/z)*‖fractionalDensity d 0 f x v‖) := mul_le_mul_of_nonneg_left (diff_bound hd hp x v f) hp.le
        _ = _ := by field_simp) (hi.norm.const_mul _) (Eventually.of_forall hlim)
  have ha : Tendsto (fun z : ℝ => (1/(2*kernelMass d))*∫ v, z*responseDiff d f x z v) (𝓝[>] 0) (𝓝 0) := by
    simpa using hdc.const_mul (1/(2*kernelMass d))
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [(amp_derivative_at hd hz x hf hi).deriv, integral_const_mul]; ring

private theorem field_decomp {d z M : ℝ} (hd : 3/2<d) (hz : 0<z) (x : E3)
    {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y|≤M) :
    sourcedField d f x z = z^(3-d)*f x+z^d*amp d f x z := by
  have hn := (Real.rpow_pos_of_pos hz (2*d-3)).ne'
  have ha := (div_eq_iff hn).1 (fractional_response_identity hd hz x hf hM)
  change z^(d-3)*sourcedField d f x z-f x=amp d f x z*z^(2*d-3) at ha
  calc
    _ = z^(3-d)*(z^(d-3)*sourcedField d f x z) := by rw [←mul_assoc, ←Real.rpow_add hz, show (3-d)+(d-3)=0 by ring]; simp
    _ = z^(3-d)*(f x+amp d f x z*z^(2*d-3)) := by congr 1; linarith only [ha]
    _ = _ := by rw [mul_add, mul_comm (amp d f x z), ←mul_assoc, ←Real.rpow_add hz, show (3-d)+(2*d-3)=d by ring]

/-- At every boundary point, the finite result is the limit of the actual
subtracted normal momentum, not only a difference quotient. -/
theorem canonical_fractional_response_of_integrable {d M : ℝ} (hd : 3/2<d)
    (x : E3) {f : E3 → ℝ} (hf : Continuous f) (hM : ∀ y, |f y|≤M)
    (hi : Integrable (fractionalDensity d 0 f x)) :
    Tendsto (subtractedRadialResponse d (sourcedField d f x)) (𝓝[>] 0)
      (𝓝 (((2*d-3)/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d 0 f x v)) := by
  have hA : Tendsto (amp d f x) (𝓝[>] 0) (𝓝 (amp d f x 0)) :=
    (fractional_response_of_integrable hd x hf hM hi).congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz using fractional_response_identity hd hz x hf hM)
  have hA' := amp_euler_tendsto hd x hf hi
  have heq : subtractedRadialResponse d (sourcedField d f x) =ᶠ[𝓝[>] (0:ℝ)]
      fun z => (2*d-3)*amp d f x z+z*deriv (amp d f x) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : 0<z := hz
    have he : sourcedField d f x =ᶠ[𝓝 z] fun t => t^(3-d)*f x+t^d*amp d f x t := by
      filter_upwards [lt_mem_nhds hp] with t ht using field_decomp hd ht x hf hM
    have ha := (amp_derivative_at hd hp x hf hi).differentiableAt.hasDerivAt
    have hder := ((Real.hasDerivAt_rpow_const (p:=3-d) (Or.inl hp.ne')).mul_const (f x)).add
      ((Real.hasDerivAt_rpow_const (p:=d) (Or.inl hp.ne')).mul ha)
    rw [subtractedRadialResponse, he.deriv_eq, he.self_of_nhds, show deriv (fun t : ℝ => t^(3-d)*f x+t^d*amp d f x t) z = (3-d)*z^(3-d-1)*f x+(d*z^(d-1)*amp d f x z+z^d*deriv (amp d f x) z) from hder.deriv,
      Real.rpow_sub hp (3-d) 1, Real.rpow_sub hp d 1, Real.rpow_one]
    have hr := (Real.rpow_pos_of_pos hp d).ne'
    field_simp; ring
  apply (tendsto_congr' heq).2
  have hlim := (hA.const_mul (2*d-3)).add hA'
  convert hlim using 2
  unfold amp; ring

/-- Bounded C² sources automatically satisfy the integrability premise in the open BF window. -/
theorem canonical_fractional_response {d M : ℝ} (hd : 3/2<d) (hd' : d<5/2)
    (x : E3) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hM : ∀ y, |f y|≤M) :
    Tendsto (subtractedRadialResponse d (sourcedField d f x)) (𝓝[>] 0)
      (𝓝 (((2*d-3)/(2*kernelMass d)) * ∫ v : E3, fractionalDensity d 0 f x v)) := by
  obtain ⟨C,hC⟩ := quadratic_increment_of_C2 hf x
  exact canonical_fractional_response_of_integrable hd x hf.continuous hM
    (fractionalDensity_integrable hd hd' x hf.continuous hM hC)

#print axioms canonical_fractional_response
end
end AdS4CFT3.Scalar
