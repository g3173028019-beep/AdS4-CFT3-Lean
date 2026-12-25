import AdS4CFT3.DiskQESNonlinearExactMinimum
import AdS4CFT3.DiskQESCovariantRegulatedFamily

/-!
# Genuine physical z-cutoff of the nonlinear spatial normal graph

For an anchored graph with logarithmic radius u=log R+h, the
actual depth is R t exp(h(t)), not fixed t. Its retained radial
set matches the true level-set cutoff for f=exp(−h). Decompose
the physical area into its vacuum 1/t² density on that level
set and the integrable exact nonlinear area defect. The former
has the same renormalized finite part by the trace estimate;
dominated convergence removes the regulator from the latter.
No monotone radial crossing is required.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT RoughCutoff

def inverseRadius (h : ℝ→ℝ) (t : ℝ) := exp (-h t)
def physicalRayArea (p : ℝ) (h g q : ℝ→ℝ) :=
  ∫t in retained p (inverseRadius h),density t (g t) (q t)

theorem physical_cutoff_geometry {R eps t : ℝ} (P : 0<R) (T : t∈Ioc (0:ℝ) 1)
    (h : ℝ→ℝ) :
    t∈retained (eps/R) (inverseRadius h) ↔ eps≤depth t (log R+h t) := by
  rw [z_region (f:=inverseRadius h) P (exp_pos _) T]
  unfold inverseRadius depth
  rw [exp_add,exp_log P,exp_neg,div_inv_eq_mul]; ring_nf

theorem trace_ray_limit {f : ℝ→ℝ} {m M C : ℝ} (H : Trace f 1 m M C) :
    Tendsto (fun p=>ray p f-1/p) (𝓝[>] (0:ℝ)) (𝓝 (-1)) := by
  have E:=bounds_eventually H.lower_pos M C
  have Q : Tendsto (fun p:ℝ=>(2*C*M^2/m^2)*p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have J : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,mul_zero] using J.const_mul (2*C*M^2/m^2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ Q
  filter_upwards [self_mem_nhdsWithin,E] with p (P:0<p) S
  have B : p*(1+band C p M)≤1 :=
    (mul_le_mul_of_nonneg_left (add_le_add H.rim.2 le_rfl) P.le).trans S.2
  simpa only [Real.norm_eq_abs,mul_one,sub_neg_eq_add] using uniform_error P H S.1 B

theorem area_defect_limit {f A : ℝ→ℝ} (F : Measurable f)
    (I : IntegrableOn A (Ioc (0:ℝ) 1)) {M : ℝ} (M0 : 0<M)
    (B : ∀t∈Ioc (0:ℝ) 1,f t≤M) :
    Tendsto (fun p:ℝ=>∫t in retained p f,A t) (𝓝[>] (0:ℝ)) (𝓝 (∫t in Ioc (0:ℝ) 1,A t)) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let D:=fun p:ℝ=>(retained p f).indicator A
  have Dm (p : ℝ) : MeasurableSet (retained p f):=borel p F
  have L : Tendsto (fun p:ℝ=>∫t,D p t ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫t,A t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (F:=D) (f:=A) (fun t=>‖A t‖)
    · exact Eventually.of_forall fun p=>I.aestronglyMeasurable.indicator (Dm p)
    · apply Eventually.of_forall; intro p
      apply ae_of_all; intro t
      unfold D; by_cases T:t∈retained p f <;> simp [T,norm_nonneg]
    · exact I.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (div_pos T.1 M0)] with p P
      have H : t∈retained p f := ⟨T,
        (mul_le_mul_of_nonneg_left (B t T) P.1.le).trans ((lt_div_iff₀ M0).mp P.2).le⟩
      simp [D,H]
  have E(p : ℝ) : (∫t,D p t ∂μ)=∫t in retained p f,A t := by
    have S : retained p f⊆Ioc (0:ℝ) 1:=fun _ T=>T.1
    unfold D μ; rw [integral_indicator (Dm p),Measure.restrict_restrict_of_subset S]
  exact L.congr (fun p=>E p)

theorem exact_physical_area_split {h g q : ℝ→ℝ} {m M C p : ℝ}
    (P : 0<p) (HC : Continuous h) (H : Trace (inverseRadius h) 1 m M C)
    (I : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1) :
    physicalRayArea p h g q=ray p (inverseRadius h)+
      ∫t in retained p (inverseRadius h),subDensity t (g t) (q t) := by
  have A : retained p (inverseRadius h)⊆Icc (p*m) 1 := by
    rintro t ⟨T,Q⟩
    exact ⟨(mul_le_mul_of_nonneg_left (H.val t T).1 P.le).trans Q,T.2⟩
  have B := (truncated_density (mul_pos P H.lower_pos)).mono_set A
  have D : IntegrableOn (fun t=>subDensity t (g t) (q t)) (retained p (inverseRadius h)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (exact_area_integrable I) |>.mono_set (fun _ T=>T.1)
  unfold physicalRayArea ray
  rw [←integral_add B D]
  apply setIntegral_congr_fun
  · exact borel p ((continuous_exp.comp HC.neg).measurable)
  · intro t T; unfold subDensity density; dsimp only; rw [base_root]; ring

theorem true_spatial_finite_area {h g q : ℝ→ℝ} (HC : Continuous h)
    {m M C : ℝ} (H : Trace (inverseRadius h) 1 m M C)
    (I : IntervalIntegrable (fun t=>quadratic t (g t) (q t)) volume 0 1) :
    Tendsto (fun p=>physicalRayArea p h g q-1/p) (𝓝[>] (0:ℝ))
      (𝓝 (-1+∫t in (0:ℝ)..1,subDensity t (g t) (q t))) := by
  have F : Measurable (inverseRadius h):=(continuous_exp.comp HC.neg).measurable
  have A:=trace_ray_limit H
  have B:=area_defect_limit F
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (exact_area_integrable I))
    (H.lower_pos.trans_le (H.rim.1.trans H.rim.2)) (fun t T=>(H.val t T).2)
  rw [←intervalIntegral.integral_of_le zero_le_one] at B
  apply (A.add B).congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  rw [exact_physical_area_split P HC H I]; ring

#print axioms area_defect_limit
#print axioms true_spatial_finite_area
end AdS4CFT3.DiskQES.Nonlinear
