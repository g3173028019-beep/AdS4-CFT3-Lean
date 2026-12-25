import AdS4CFT3.DiskQESAngularUniformGapRadialSlope

/-!
# Physical graph reconstruction at arbitrary pointwise-subcritical radial strength

The same exact nonlinear primitive used in the verified
small-source model is a genuine finite physical periodic
graph whenever the actual prescribed tail has uniform
gap δ>0. In particular the weighted inverse is not just
measurable L²: it has an explicit physical graph in the
actual periodic gradient completion. The proof keeps
the anchored cubic UV trace and true axial endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem general_radial_primitive_continuous {F : ℝ→ℝ} {eps : ℝ}
    (I : IntervalIntegrable (radialAffineChartSlope eps F) volume 0 1):
    Continuous (radialAffinePrimitive eps F) := by
  have C:ContinuousOn (fun t=>∫x in 0..t,radialAffineChartSlope eps F x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
      I (a:=(0:ℝ)) left_mem_uIcc
  have V:Continuous infinitePhysicalClamp:=by unfold infinitePhysicalClamp;fun_prop
  rw [←continuousOn_univ]
  exact C.comp V.continuousOn (fun t _=>infinite_clamp_mem t)

theorem general_radial_primitive_derivative {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Ioo (0:ℝ) 1)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    HasDerivAt (radialAffinePrimitive eps F) (radialAffineNonlinearSlope eps F t) t := by
  have C:ContinuousAt (radialAffineChartSlope eps F) t:=by
    apply (general_radial_inverse_slope_differentiable S eps T (D.trans_le (G t T))).continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact radial_affine_chart_slope_interior X
  have I:IntervalIntegrable (radialAffineChartSlope eps F) volume 0 t:=
    (actual_uniform_gap_radial_slope_integrable S E D G).mono_set (by
      rw [uIcc_of_le T.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right T.2.le)
  have A:=intervalIntegral.integral_hasDerivAt_right I
    (general_radial_inverse_slope_measurable S eps fun x X=>D.trans_le (G x X)).stronglyMeasurable.stronglyMeasurableAtFilter C
  rw [radial_affine_chart_slope_interior T] at A
  apply A.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold radialAffinePrimitive infinitePhysicalClamp
  rw [min_eq_right X.2.le,max_eq_right X.1.le]

theorem general_radial_graph_derivative {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Ioo (0:ℝ) 1)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)) (φ : ℝ):
    graphRadial (radialAffinePhysicalGraph eps F) t φ=radialAffineChartSlope eps F t := by
  rw [radial_affine_chart_slope_interior T]
  exact (general_radial_primitive_derivative S E D T G).deriv

theorem general_radial_primitive_global_norm {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Icc (0:ℝ) 1)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    |radialAffinePrimitive eps F t|≤2*radialUniformGapScale eps δ F := by
  let L:=radialUniformGapScale eps δ F
  have I:IntegrableOn (radialAffineChartSlope eps F) (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (actual_uniform_gap_radial_slope_integrable S E D G)
  have KI:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) volume 0 1:=by
    simpa only [sub_self,sub_zero] using ((KI.comp_sub_left 1).symm).const_mul L
  have JD:IntegrableOn (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J
  have M:=setIntegral_mono_on I.norm JD measurableSet_Ioo (fun x X=>actual_uniform_gap_radial_slope_global_envelope S E D X (G x X))
  have A:(∫x in Ioo (0:ℝ) 1,L*(1-x)^(-(1/2:ℝ)))=2*L:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x:ℝ=>x^(-(1/2:ℝ))) 1]
    norm_num only [sub_self,sub_zero]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ))),one_rpow,Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0),sub_zero]
    ring
  have C:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right T.2
  rw [radial_affine_primitive_interior_value T,intervalIntegral.integral_of_le T.1,integral_Ioc_eq_integral_Ioo,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_set I.norm (ae_of_all _ fun x=>norm_nonneg (radialAffineChartSlope eps F x)) (ae_of_all _ C)).trans
      (M.trans_eq A))

theorem general_radial_primitive_cubic {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ t : ℝ} (E : 0≤eps) (D : 0<δ) (T : t∈Icc (0:ℝ) 1)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    |radialAffinePrimitive eps F t|≤16*radialUniformGapScale eps δ F*t^3 := by
  let L:=radialUniformGapScale eps δ F
  have L0:0≤L:=radial_gap_scale_nonneg E
  by_cases K:t≤1/2
  · have M:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=2*L*t^2)
      (f:=radialAffineChartSlope eps F) (fun x X=>by
        rw [uIoc_of_le T.1] at X
        have X0:x∈Ioo (0:ℝ) 1:=⟨X.1,X.2.trans_lt (K.trans_lt (by norm_num))⟩
        have U:=actual_uniform_gap_radial_slope_envelope S E D X0 (G x X0)
        have V:1/2≤sqrt (1-x):=by
          apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (sqrt_nonneg _)).mp
          rw [sq_sqrt (sub_nonneg.mpr X0.2.le)]
          linarith only [X.2,K]
        rw [Real.norm_eq_abs]
        apply U.trans
        apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/2) V).trans
        have Y:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X.1.le X.2 2) (show 0≤2*L by positivity)
        nlinarith only [Y])
    rw [sub_zero,abs_of_nonneg T.1,Real.norm_eq_abs] at M
    rw [radial_affine_primitive_interior_value T]
    nlinarith only [M,mul_nonneg L0 (pow_nonneg T.1 3)]
  · have A:=general_radial_primitive_global_norm S E D T G
    have B:(1/2:ℝ)^3≤t^3:=pow_le_pow_left₀ (by norm_num) (le_of_not_ge K) 3
    have C:=mul_le_mul_of_nonneg_left B (by positivity : 0≤16*L)
    nlinarith only [A,C]

theorem general_radial_uniform_gap_graph_physical {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    {eps δ : ℝ} (E : 0≤eps) (D : 0<δ)
    (G : ∀x∈Ioo (0:ℝ) 1,δ≤exactRadialCurrentGap x (radialAffineStateCurrent eps F x)):
    PhysicalFiniteGraph (radialAffinePhysicalGraph eps F) := by
  let h:=radialAffinePhysicalGraph eps F
  let L:=radialUniformGapScale eps δ F
  have L0:0≤L:=radial_gap_scale_nonneg E
  have R:measuredGraphR h=ᵐ[diskMeasure] (fun x=>radialAffineChartSlope eps F x.1):=by
    filter_upwards [ae_actual_depth] with x X
    exact general_radial_graph_derivative S E D X G x.2
  have A:measuredGraphA h=fun _=>0:=funext fun x=>radial_affine_graph_angular eps F x.1 x.2
  have M1:AEMeasurable (measuredGraphR h) diskMeasure:=
    ((general_radial_inverse_slope_measurable S eps fun x X=>D.trans_le (G x X)).comp measurable_fst).aemeasurable.congr R.symm
  have M2:AEMeasurable (measuredGraphA h) diskMeasure:=by rw [A];exact aemeasurable_const
  have I:Integrable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure:=by
    apply (integrable_const (L^2/2)).mono'
    · have W:AEMeasurable (fun x:ℝ×ℝ=>radialWeight x.1) diskMeasure:=(by unfold radialWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>radialWeight x.1)).aemeasurable
      have V:AEMeasurable (fun x:ℝ×ℝ=>angularWeight x.1) diskMeasure:=(by unfold angularWeight ang;fun_prop : Measurable (fun x:ℝ×ℝ=>angularWeight x.1)).aemeasurable
      exact ((((W.mul (M1.pow_const (2:ℕ))).add (V.mul (M2.pow_const (2:ℕ)))).div_const 2)).aestronglyMeasurable
    · filter_upwards [R,ae_actual_depth] with x RR X
      have J:0≤fullQuad (measuredGraphR h) (measuredGraphA h) x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      rw [Real.norm_of_nonneg J]
      unfold fullQuad quadratic
      rw [RR,A]
      simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      have B:=actual_uniform_gap_radial_slope_energy S E D X (G x.1 X)
      have W:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
      exact div_le_div_of_nonneg_right (B.trans (by simpa using mul_le_mul_of_nonneg_left W (sq_nonneg L))) (by norm_num)
  have J:InteriorGraphJets h:=by
    constructor
    · intro t T φ
      exact (general_radial_primitive_derivative S E D T G).differentiableAt
    · intro t T φ
      exact differentiableAt_const _
    · intro t T φ
      apply (general_radial_inverse_slope_differentiable S eps T (D.trans_le (G t T))).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      rw [general_radial_graph_derivative S E D X G,radial_affine_chart_slope_interior X]
    · intro t T φ
      exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>radial_affine_graph_angular eps F x φ)
    · intro t T φ
      exact (differentiableAt_const (c:=radialAffineChartSlope eps F t)).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>general_radial_graph_derivative S E D T G x)
    · intro t T φ
      exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun x=>radial_affine_graph_angular eps F t x)
  exact ⟨J,(general_radial_primitive_continuous (actual_uniform_gap_radial_slope_integrable S E D G)).measurable.comp measurable_fst,
    M1,M2,I,⟨16*L,mul_nonneg (by norm_num) L0,fun t T φ=>general_radial_primitive_cubic S E D T G⟩⟩

#print axioms general_radial_uniform_gap_graph_physical
end AdS4CFT3.DiskQES.Angular
