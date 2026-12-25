import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore

/-!
# Actual anchored height L² bound from the full physical Jacobi norm

The radial Hardy estimate passes to the true anchored rim
by the physical cubic trace and integrates over every
physical azimuth for almost every radial energy slice.
The axis logarithm is genuinely integrable and its integral
on the unit chart equals one. Consequently the actual full
height L² is bounded by the physical radial gradient energy,
and hence by twice the physical Jacobi energy. This gives
a continuous height realization of energy-space limits.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance physicalHeightFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem physical_graph_rim_height_zero {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (φ : ℝ):
    Tendsto (fun t=>h t φ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,C0,J⟩:=H.uvCubic
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=(X.pow 3).const_mul C;rw [zero_pow (by decide),mul_zero] at A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ A
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [Real.norm_eq_abs];exact J t (Ioo_subset_Icc_self T) φ

theorem physical_graph_radial_hardy_point {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (φ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (I : IntegrableOn (fun s=>radialWeight s*(graphRadial h s φ)^2) (Ioo (0:ℝ) 1) volume):
    (h t φ)^2≤(∫s in Ioo (0:ℝ) 1,radialWeight s*(graphRadial h s φ)^2)*(-log (1-t)) := by
  let u:=fun s=>h s φ
  have U:radialC2 u:=fun x X=>⟨H.jets.p0 x X φ,H.jets.pt x X φ⟩
  have L:=physical_graph_rim_height_zero H φ
  have A:Tendsto (fun r=>(u t-u r)^2) (𝓝[>] (0:ℝ)) (𝓝 ((u t)^2)):=by
    have X: Tendsto (fun _ : ℝ=>u t) (𝓝[>] (0:ℝ)) (𝓝 (u t)):=tendsto_const_nhds
    simpa only [sub_zero] using (X.sub L).pow 2
  apply le_of_tendsto A
  filter_upwards [Ioo_mem_nhdsGT T.1] with r R
  exact radial_compact_weighted_cauchy U ⟨R.1,R.2.trans T.2⟩ T R.2 I

theorem radial_axis_log_integrable : IntegrableOn (fun t:ℝ=> -log (1-t)) (Ioo (0:ℝ) 1) volume := by
  have I:IntervalIntegrable log volume 0 1:=intervalIntegral.intervalIntegrable_log'
  have E:IntervalIntegrable (fun x:ℝ=>log (1-x)) volume 0 1:=by
    simpa only [sub_self,sub_zero] using I.symm.comp_sub_left 1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp E.neg

theorem radial_axis_log_integral : (∫t in Ioo (0:ℝ) 1,-log (1-t))=1 := by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left log 1]
  norm_num [integral_log]

theorem physical_graph_height_memLp {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    MemLp (measuredGraphHeight h) 2 diskMeasure := by
  obtain ⟨C,C0,B⟩:=H.uvCubic
  rw [memLp_two_iff_integrable_sq H.measuredHeight.aestronglyMeasurable]
  apply (integrable_const (C^2)).mono' ((H.measuredHeight.pow_const (2:ℕ)).aestronglyMeasurable)
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have E:|measuredGraphHeight h x|≤C:=(B x.1 T x.2).trans ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ T.1 T.2 : x.1^3≤1) C0).trans_eq (mul_one _))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) C0).mpr E

theorem physical_radial_energy_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    Integrable (fun x:ℝ×ℝ=>radialWeight x.1*(measuredGraphR h x)^2) diskMeasure := by
  apply ((physical_weighted_R_memLp H).integrable_sq).congr
  filter_upwards [ae_actual_depth] with x X
  unfold physicalWeightedR
  have W:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  rw [mul_pow,sq_sqrt W]

theorem physical_graph_height_l2_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    (∫x,(measuredGraphHeight h x)^2 ∂diskMeasure)≤∫x,radialWeight x.1*(measuredGraphR h x)^2 ∂diskMeasure := by
  have I:Integrable (fun x=>(measuredGraphHeight h x)^2) diskMeasure:=(physical_graph_height_memLp H).integrable_sq
  have J:=physical_radial_energy_integrable H
  unfold diskMeasure at I J ⊢
  rw [integral_prod_symm _ I,integral_prod_symm _ J]
  apply integral_mono_ae I.integral_prod_right J.integral_prod_right
  filter_upwards [I.prod_left_ae,J.prod_left_ae] with φ K L
  let E:=∫s in Ioo (0:ℝ) 1,radialWeight s*(graphRadial h s φ)^2
  change (∫t in Ioo (0:ℝ) 1,(h t φ)^2)≤E
  have P:(∫t in Ioo (0:ℝ) 1,(h t φ)^2)≤∫t in Ioo (0:ℝ) 1,E*(-log (1-t)):=by
    apply integral_mono_ae K (radial_axis_log_integrable.const_mul E)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
    exact physical_graph_radial_hardy_point H φ T L
  rw [integral_const_mul,radial_axis_log_integral,mul_one] at P
  exact P

theorem physical_graph_height_l2_jacobi_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    (∫x,(measuredGraphHeight h x)^2 ∂diskMeasure)≤2*graphQuadValue h := by
  apply (physical_graph_height_l2_bound H).trans
  unfold graphQuadValue
  rw [←integral_const_mul]
  apply integral_mono_ae (physical_radial_energy_integrable H) (H.finiteQuad.const_mul 2)
  filter_upwards [ae_actual_depth] with x X
  have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  unfold fullQuad quadratic
  nlinarith only [mul_nonneg W (sq_nonneg (measuredGraphA h x))]

#print axioms physical_graph_radial_hardy_point
#print axioms physical_graph_height_l2_jacobi_bound
end AdS4CFT3.DiskQES.Angular
