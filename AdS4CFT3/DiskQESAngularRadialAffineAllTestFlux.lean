import AdS4CFT3.DiskQESAngularRadialAffineStateForce

/-!
# Exact nonlinear radial tail current against all physical tests
For every actual physical finite graph trial, the true
current times the trial height has zero limits at both
physical endpoints. At the rim this follows from its
cubic anchored height and bounded actual tail current; at
the axis the current vanishes as sqrt(1−t), while the trial
height is bounded (no artificial axial Dirichlet value).
Integrate the actual current derivative εF by parts along
each physical radial ray, then use genuine product Fubini
to obtain the all-angle physical weak equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_affine_test_flux_rim {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (φ : ℝ):
    Tendsto (fun t=>radialAffineStateCurrent eps F t*g t φ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,C0,B⟩:=G.uvCubic
  let a:=eps*radialAffineSourceNorm F
  have A0:0≤a:=mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg F)
  have L:Tendsto (fun t:ℝ=>a*C*t^3) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have L:Continuous (fun t:ℝ=>a*C*t^3):=continuous_const.mul (continuous_id.pow 3)
    simpa using L.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have R:=radial_affine_current_tail_bound S.epsNonneg S.sourceL2 T
  have K:sqrt (1-t)≤1:=(sqrt_le_sqrt (show 1-t≤1 by linarith only [T.1])).trans_eq sqrt_one
  have R0:|radialAffineStateCurrent eps F t|≤a:=R.trans (by
    change a*sqrt (1-t)≤a
    simpa only [mul_one] using mul_le_mul_of_nonneg_left K A0)
  exact (mul_le_mul R0 (B t (Ioo_subset_Icc_self T) φ) (abs_nonneg _) A0).trans_eq (by ring)

theorem actual_radial_affine_test_flux_axis {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (φ : ℝ):
    Tendsto (fun t=>radialAffineStateCurrent eps F t*g t φ) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨C,C0,B⟩:=G.uvCubic
  let a:=eps*radialAffineSourceNorm F
  have A0:0≤a:=mul_nonneg S.epsNonneg (radial_affine_source_norm_nonneg F)
  have L:Tendsto (fun t:ℝ=>a*C*sqrt (1-t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have C0:Continuous (fun t:ℝ=>a*C*sqrt (1-t)):=continuous_const.mul
      (continuous_sqrt.comp (continuous_const.sub continuous_id))
    simpa using C0.continuousAt (x:=(1:ℝ)) |>.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have R:=radial_affine_current_tail_bound S.epsNonneg S.sourceL2 T
  have K:t^3≤1:=pow_le_one₀ T.1.le T.2.le
  have B0:|g t φ|≤C:=(B t (Ioo_subset_Icc_self T) φ).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left K C0)
  exact (mul_le_mul R B0 (abs_nonneg _) (mul_nonneg A0 (sqrt_nonneg _))).trans_eq (by ring)

theorem actual_radial_affine_ray_weak_equation {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (φ : ℝ)
    (I : IntegrableOn (fun t=>radialAffineStateCurrent eps F t*graphRadial g t φ) (Ioo (0:ℝ) 1) volume)
    (K : IntegrableOn (fun t=>F t*g t φ) (Ioo (0:ℝ) 1) volume):
    (∫t in Ioo (0:ℝ) 1,radialAffineStateCurrent eps F t*graphRadial g t φ)+
      eps*(∫t in Ioo (0:ℝ) 1,F t*g t φ)=0 := by
  have I0:IntervalIntegrable (fun t=>radialAffineStateCurrent eps F t*graphRadial g t φ) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr I
  have K0:IntervalIntegrable (fun t=>eps*(F t*g t φ)) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (K.const_mul _)
  have D:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun t=>radialAffineStateCurrent eps F t*g t φ)
      (radialAffineStateCurrent eps F t*graphRadial g t φ+eps*(F t*g t φ)) t:=by
    intro t T
    apply ((radial_affine_current_hasDerivAt S T).fun_mul (G.jets.p0 t T φ).hasDerivAt).congr_deriv
    unfold graphRadial
    ring
  have A:=actual_radial_affine_test_flux_rim S G φ
  have B:=actual_radial_affine_test_flux_axis S G φ
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one D (I0.add K0) A B
  rwa [intervalIntegral.integral_add I0 K0,intervalIntegral.integral_const_mul,sub_zero,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at E

theorem actual_radial_affine_all_test_weak_equation {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    (∫x,radialAffineStateCurrent eps F x.1*measuredGraphR g x ∂diskMeasure)+
      eps*(∫x,F x.1*measuredGraphHeight g x ∂diskMeasure)=0 := by
  let f:=fun x:ℝ×ℝ=>radialAffineStateCurrent eps F x.1*measuredGraphR g x
  let k:=fun x:ℝ×ℝ=>F x.1*measuredGraphHeight g x
  have I:Integrable f diskMeasure:=actual_radial_affine_area_work_integrable S G
  have K:Integrable k diskMeasure:=actual_radial_affine_state_work_integrable S G
  change (∫x,f x ∂diskMeasure)+eps*(∫x,k x ∂diskMeasure)=0
  unfold diskMeasure at I K ⊢
  rw [integral_prod_symm _ I,integral_prod_symm _ K]
  rw [←integral_const_mul,←integral_add I.integral_prod_right (K.integral_prod_right.const_mul eps)]
  have E:(fun φ=> (∫t in Ioo (0:ℝ) 1,f (t,φ))+eps*(∫t in Ioo (0:ℝ) 1,k (t,φ)))=ᵐ[fullCircleVolume] 0:=by
    filter_upwards [I.prod_left_ae,K.prod_left_ae] with φ A B
    exact actual_radial_affine_ray_weak_equation S G φ A B
  unfold fullCircleVolume at E
  rw [integral_congr_ae E]
  simp

#print axioms actual_radial_affine_all_test_weak_equation
end AdS4CFT3.DiskQES.Angular
