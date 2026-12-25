import AdS4CFT3.DiskQESCovariantConeDirichlet

/-!
# Strict bulk ordering of nested CFT₃ light-cone cuts

The positive Dirichlet kernel does more than preserve extrema: any
strict opening on one boundary arc separates the two interior cones
along *every* generator. We compute a uniform quantitative separation
at each physical depth t. The result concerns the explicit extremal
graphs on the common light cone, not general bulk maximin surfaces.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeKernel

def meanRim (b : ℝ→ℝ) := (∫y in -π..π,b y)/(2*π)
def minimumKernel (t : ℝ) := t^3/(1+lat t)^2

theorem kernel_floor {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (θ : ℝ) :
    0<minimumKernel t ∧ minimumKernel t≤bulk t θ := by
  have a:=(lat_data T).1
  have h : denom t θ≤1+lat t := by
    unfold denom
    nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) a.le]
  unfold minimumKernel bulk
  exact ⟨div_pos (pow_pos T.1 _) (sq_pos_of_pos (by linarith only [a])),
    div_le_div_of_nonneg_left (pow_nonneg T.1.le _) (sq_pos_of_pos (denom_pos T θ))
      (pow_le_pow_left₀ (denom_pos T θ).le h 2)⟩

theorem mean_pos_of_arc {f : ℝ→ℝ} (C : Continuous f) (N : ∀x,0≤f x)
    (S : ∃x∈Icc (-π) π,0<f x) : 0<meanRim f := by
  have H:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ : ℝ=>0) (g:=f) (show -π<π by linarith only [pi_pos])
    continuousOn_const C.continuousOn (fun x _=>N x) S
  unfold meanRim; apply div_pos _ (by positivity)
  simpa only [intervalIntegral.integral_zero] using H

theorem extension_difference {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    extension c t φ-extension b t φ=extension (fun x=>c x-b x) t φ := by
  have A:=(integrand_continuous kernel_regular.1 T B φ).intervalIntegrable (μ:=volume) (-π) π
  have D:=(integrand_continuous kernel_regular.1 T C φ).intervalIntegrable (μ:=volume) (-π) π
  unfold extension average; simp_rw [mul_sub]; rw [intervalIntegral.integral_sub D A,sub_div]

theorem uniform_order_gap {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c) (N : ∀y,b y≤c y)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    minimumKernel t*meanRim (fun y=>c y-b y)≤extension c t φ-extension b t φ := by
  rw [extension_difference B C T φ]
  let f:=fun y=>c y-b y
  have D : Continuous f := C.sub B
  have A : Continuous (fun y=>minimumKernel t*f y) := continuous_const.mul D
  have H:=intervalIntegral.integral_mono_on (show -π≤π by linarith only [pi_pos])
    (A.intervalIntegrable (μ:=volume) (-π) π)
    ((integrand_continuous kernel_regular.1 T D φ).intervalIntegrable _ _)
    (fun y _=>mul_le_mul_of_nonneg_right (kernel_floor T (φ-y)).2 (sub_nonneg.mpr (N y)))
  rw [intervalIntegral.integral_const_mul] at H
  change minimumKernel t*((∫y in -π..π,f y)/(2*π))≤(∫y in -π..π,bulk t (φ-y)*f y)/(2*π)
  rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right H (by positivity)

theorem strict_interior_nesting {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    (order : ∀y,b y≤c y) (arc : ∃y∈Icc (-π) π,b y<c y)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : extension b t φ<extension c t φ := by
  obtain ⟨y,Y,S⟩:=arc
  have H:=mean_pos_of_arc (C.sub B) (fun x=>sub_nonneg.mpr (order x)) ⟨y,Y,sub_pos.mpr S⟩
  exact sub_pos.mp ((mul_pos (kernel_floor T φ).1 H).trans_le (uniform_order_gap B C order T φ))

theorem interior_value_pos {b : ℝ→ℝ} (B : Continuous b) (P : ∀y,0<b y) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) : 0<extension b t φ := by
  apply div_pos _ (by positivity)
  apply intervalIntegral.intervalIntegral_pos_of_pos
    ((integrand_continuous kernel_regular.1 T B φ).intervalIntegrable _ _)
  · intro x; exact mul_pos ((kernel_floor T (φ-x)).1.trans_le (kernel_floor T (φ-x)).2) (P x)
  · linarith only [pi_pos]

/-- Inverse ordering of the actual affine distances R/f along the common
bulk null ray; the reciprocal coordinate is not itself this distance. -/
theorem affine_ray_separation {b c : ℝ→ℝ} (B : Continuous b) (C : Continuous c)
    (positive : ∀y,0<b y) (order : ∀y,b y≤c y) (arc : ∃y∈Icc (-π) π,b y<c y)
    {R t : ℝ} (r : 0<R) (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    R/extension c t φ<R/extension b t φ := by
  exact div_lt_div_of_pos_left r (interior_value_pos B positive T φ) (strict_interior_nesting B C order arc T φ)

#print axioms uniform_order_gap
#print axioms affine_ray_separation
end AdS4CFT3.DiskQES.ConeKernel
