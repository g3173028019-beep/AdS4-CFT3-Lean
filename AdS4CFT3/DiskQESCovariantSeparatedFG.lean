import AdS4CFT3.DiskQESCovariantConeDirichlet

/-!
# Exact normalizable near-boundary mode from sources on separated rays

At an untouched arc of a null rim the flat Dirichlet and local second
order coefficients vanish for a deformation supported away from the
observation angle. The leading change of the true extremal graph is
order t³, with kernel [1−cos(φ−y)]⁻²/(2π). The support gap is necessary:
the unrestricted kernel has a diagonal contact singularity. No value
is assigned to that distribution by integrating it naively here.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

structure Separated (f : ℝ→ℝ) (φ : ℝ) where
  continuous : Continuous f
  mass : ℝ
  gap : ℝ
  gap_pos : 0<gap
  gap_le_one : gap≤1
  bound : ∀y∈Icc (-π) π,|f y|≤mass
  away : ∀y∈Icc (-π) π,f y≠0→gap≤1-cos (φ-y)

def responseDensity (f : ℝ→ℝ) (φ t y : ℝ) := f y/denom t (φ-y)^2
def normalizedShape (f : ℝ→ℝ) (φ t : ℝ) := (∫y in -π..π,responseDensity f φ t y)/(2*π)

theorem lat_at_rim : lat 0=1 := by norm_num [lat]
theorem zero_denominator (θ : ℝ) : denom 0 θ=1-cos θ := by simp [denom,lat_at_rim]

theorem Separated.denominator {f : ℝ→ℝ} {φ t y : ℝ} (S : Separated f φ)
    (T : t∈Ioo (0:ℝ) 1) (Y : y∈Icc (-π) π) (N : f y≠0) : S.gap≤denom t (φ-y) := by
  have a:=(lat_data T).1; have b:=(lat_data T).2.1.le
  unfold denom
  by_cases h : 0≤cos (φ-y)
  · exact (S.away y Y N).trans (sub_le_sub_left (mul_le_of_le_one_left h b) 1)
  · exact S.gap_le_one.trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos a.le (le_of_not_ge h)])

theorem Separated.mass_nonneg {f : ℝ→ℝ} {φ : ℝ} (S : Separated f φ) : 0≤S.mass :=
  (abs_nonneg (f 0)).trans (S.bound 0 ⟨by linarith only [pi_pos],pi_pos.le⟩)

theorem Separated.density_bound {f : ℝ→ℝ} {φ t y : ℝ} (S : Separated f φ)
    (T : t∈Ioo (0:ℝ) 1) (Y : y∈Icc (-π) π) :
    |responseDensity f φ t y|≤S.mass/S.gap^2 := by
  by_cases h : f y=0
  · simp only [responseDensity,h,zero_div,abs_zero]; exact div_nonneg S.mass_nonneg (sq_nonneg _)
  · unfold responseDensity; rw [abs_div,abs_of_nonneg (sq_nonneg (denom t (φ-y)))]
    have h2:=pow_le_pow_left₀ S.gap_pos.le (S.denominator T Y h) 2
    exact (div_le_div_of_nonneg_right (S.bound y Y) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left S.mass_nonneg (sq_pos_of_pos S.gap_pos) h2)

theorem Separated.density_tendsto {f : ℝ→ℝ} {φ y : ℝ} (S : Separated f φ)
    (Y : y∈Icc (-π) π) :
    Tendsto (fun t=>responseDensity f φ t y) (𝓝[>] 0) (𝓝 (responseDensity f φ 0 y)) := by
  by_cases h : f y=0
  · simp only [responseDensity,h,zero_div]; exact tendsto_const_nhds
  · have c : Continuous (fun t=>denom t (φ-y)) := continuous_const.sub (lat_cont.mul continuous_const)
    have e : 0<denom 0 (φ-y) := by rw [zero_denominator]; exact S.gap_pos.trans_le (S.away y Y h)
    exact (continuousAt_const.div (c.continuousAt.pow 2) (pow_ne_zero 2 e.ne')).continuousWithinAt.tendsto

theorem normalized_is_shape {t : ℝ} (T : 0<t) (f : ℝ→ℝ) (φ : ℝ) :
    extension f t φ/t^3=normalizedShape f φ t := by
  have J (y : ℝ) : bulk t (φ-y)*f y=t^3*responseDensity f φ t y := by unfold bulk responseDensity; ring
  unfold extension average normalizedShape; simp_rw [J]; rw [intervalIntegral.integral_const_mul]
  field_simp [T.ne',pi_pos.ne']

theorem separated_shape_limit {f : ℝ→ℝ} {φ : ℝ} (S : Separated f φ) :
    Tendsto (fun t=>extension f t φ/t^3) (𝓝[>] 0)
      (𝓝 ((∫y in -π..π,f y/(1-cos (φ-y))^2)/(2*π))) := by
  have H : Tendsto (fun t=>∫y in -π..π,responseDensity f φ t y) (𝓝[>] 0)
      (𝓝 (∫y in -π..π,responseDensity f φ 0 y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>S.mass/S.gap^2)
    · refine Eventually.of_forall fun t=>?_ 
      have C:=S.continuous.measurable
      have m : Measurable (responseDensity f φ t) := by unfold responseDensity denom; fun_prop
      exact m.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
      apply ae_of_all _; intro y Y; rw [uIoc_of_le (show -π≤π by linarith only [pi_pos])] at Y
      rw [Real.norm_eq_abs]; exact S.density_bound T ⟨Y.1.le,Y.2⟩
    · exact intervalIntegrable_const
    · apply ae_of_all _; intro y Y; rw [uIoc_of_le (show -π≤π by linarith only [pi_pos])] at Y
      exact S.density_tendsto ⟨Y.1.le,Y.2⟩
  have J:=H.div_const (2*π)
  simp only [responseDensity,zero_denominator] at J ⊢
  apply J.congr'; filter_upwards [self_mem_nhdsWithin] with t (T:0<t) using (normalized_is_shape T f φ).symm

theorem separated_kernel_chord (θ : ℝ) : (1-cos θ)^2=4*sin (θ/2)^4 := by
  have e:=cos_two_mul' (θ/2); rw [show 2*(θ/2)=θ by ring] at e
  have q:=sin_sq_add_cos_sq (θ/2)
  have g : cos (θ/2)^2=1-sin (θ/2)^2 := by linarith only [q]
  rw [e,g]; ring

#print axioms separated_shape_limit
end AdS4CFT3.DiskQES.ConeKernel
