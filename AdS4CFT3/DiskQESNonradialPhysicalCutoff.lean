import AdS4CFT3.DiskQESNonradialPhysicalCutoffCore

/-!
# The physical finite part of the actual corrected nonuniform spatial disk

Uniform O(t²) trace control of exp(-h(t,φ)) at the fixed circular
rim is sufficient for every true z-level-set ray to have vacuum
finite area -1. Fubini and dominated convergence integrate this
limit on the actual azimuth, giving -2π. The integrable exact
nonlinear Gram defect then supplies the finite part of the entire
spatial graph. No fixed depth, unique radial crossing, or null-chart
assumption is invoked.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic
open RoughCutoff

def inverseRadiusRay (h : ℝ×ℝ→ℝ) (φ t : ℝ) := exp (-h (t,φ))

theorem inverse_radius_family_measurable {h : ℝ×ℝ→ℝ} (H : Measurable h):
    Measurable (fun x:ℝ×ℝ=>inverseRadiusRay h x.1 x.2) :=
  measurable_exp.comp ((H.comp measurable_swap).neg)

theorem ray_indicator_integral {h : ℝ×ℝ→ℝ} (H : Measurable h) (p φ : ℝ):
    (∫t in Ioo (0:ℝ) 1,(fullRetained p h).indicator (fun x:ℝ×ℝ=>1/x.1^2) (t,φ))=
    ray p (inverseRadiusRay h φ) := by
  rw [←integral_Ioc_eq_integral_Ioo]
  have M0 : Measurable (fun t:ℝ=>(t,φ)):=measurable_id.prodMk measurable_const
  have M : Measurable (inverseRadiusRay h φ):=measurable_exp.comp (H.comp M0).neg
  have E (t:ℝ) (T:t∈Ioc (0:ℝ) 1):
      (fullRetained p h).indicator (fun x:ℝ×ℝ=>1/x.1^2) (t,φ)=
        (retained p (inverseRadiusRay h φ)).indicator (fun t:ℝ=>1/t^2) t := by
    have A : (t,φ)∈fullRetained p h ↔ t∈retained p (inverseRadiusRay h φ):=by
      change p*exp (-h (t,φ))≤t ↔ t∈Ioc (0:ℝ) 1 ∧ p*exp (-h (t,φ))≤t
      exact ⟨fun X=>⟨T,X⟩,And.right⟩
    by_cases S:t∈retained p (inverseRadiusRay h φ)
    · rw [indicator_of_mem S,indicator_of_mem (A.mpr S)]
    · rw [indicator_of_notMem S,indicator_of_notMem (fun X=>S (A.mp X))]
  rw [setIntegral_congr_fun measurableSet_Ioc E]
  unfold ray
  have Sub : retained p (inverseRadiusRay h φ)⊆Ioc (0:ℝ) 1:=fun _ T=>T.1
  rw [integral_indicator (borel p M),Measure.restrict_restrict_of_subset Sub]

theorem full_vacuum_ray_identity {p m : ℝ} (P : 0<p) (M : 0<m)
    {h : ℝ×ℝ→ℝ} (H : Measurable h)
    (L : ∀φ,∀t∈Ioo (0:ℝ) 1,m≤exp (-h (t,φ))):
    fullVacuumCut p h=∫φ in Ioc (0:ℝ) (2*π),ray p (inverseRadiusRay h φ) := by
  have I:=vacuum_cut_integrable P M H L
  unfold fullVacuumCut
  rw [←integral_indicator (full_retained_measurable p H)]
  unfold diskMeasure at *
  rw [integral_prod_symm _ I]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ Φ
  exact ray_indicator_integral H p φ

theorem full_ray_finite_part {h : ℝ×ℝ→ℝ} (H : Measurable h)
    {m M C : ℝ} (T : ∀φ,Trace (inverseRadiusRay h φ) 1 m M C):
    Tendsto (fun p:ℝ=>fullVacuumCut p h-2*π/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun p φ=>ray p (inverseRadiusRay h φ)-1/p
  let A:=2*C*M^2/m^2
  have A0 : 0≤A:=div_nonneg (mul_nonneg (mul_nonneg zero_le_two (T 0).curvature) (sq_nonneg _)) (sq_nonneg _)
  have H1 : Tendsto (fun p:ℝ=>∫φ,f p φ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫φ:ℝ,-1 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (fun _=>1+A)
    · exact Eventually.of_forall fun p=>
        ((family_measurable (inverse_radius_family_measurable H) p).sub measurable_const).aestronglyMeasurable
    · have E : ∀ᶠ p:ℝ in 𝓝[>] 0,p<1:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin,E,bounds_eventually (T 0).lower_pos M C] with p (P:0<p) P1 Z
      apply ae_of_all; intro φ
      have U:=uniform_error P (T φ) Z.1 (by
        have R:1≤M:=(T φ).rim.2
        exact (mul_le_mul_of_nonneg_left (add_le_add R le_rfl) P.le).trans Z.2)
      have D : ‖f p φ+1‖≤A*p:=by simpa [f,A,Real.norm_eq_abs,mul_one] using U
      have E : ‖f p φ‖≤‖f p φ+1‖+1:=by
        calc
          _=‖(f p φ+1)-1‖:=by ring_nf
          _≤‖f p φ+1‖+‖(1:ℝ)‖:=norm_sub_le _ _
          _=_:=by rw [norm_one]
      linarith only [D,E,mul_le_mul_of_nonneg_left P1.le A0]
    · exact integrable_const _
    · exact ae_of_all _ fun φ=>Nonlinear.trace_ray_limit (T φ)
  have E : (∫φ:ℝ,-1 ∂μ)= -2*π := by
    unfold μ; rw [integral_const,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [sub_zero,ENNReal.toReal_ofReal (mul_nonneg zero_le_two pi_pos.le),smul_eq_mul];ring
  rw [E] at H1
  apply H1.congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  have I:=vacuum_cut_integrable P (T 0).lower_pos H
    (fun φ t T0=>(T φ).val t (Ioo_subset_Ioc_self T0) |>.1)
  have L : Integrable (fun φ=>ray p (inverseRadiusRay h φ)) μ := by
    unfold μ diskMeasure at *
    have J:=I.integral_prod_right
    exact J.congr (ae_of_all _ fun φ=>ray_indicator_integral H p φ)
  unfold f
  rw [integral_sub L (integrable_const _)]
  have E0:(∫φ:ℝ,1/p ∂μ)=2*π/p:=by
    unfold μ;rw [integral_const,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [sub_zero,ENNReal.toReal_ofReal (mul_nonneg zero_le_two pi_pos.le),smul_eq_mul];ring
  rw [E0,full_vacuum_ray_identity P (T 0).lower_pos H
    (fun φ t T0=>(T φ).val t (Ioo_subset_Ioc_self T0) |>.1)]

theorem actual_nonradial_physical_finite_part {h g q : ℝ×ℝ→ℝ} (H : Measurable h)
    {m M C : ℝ} (T : ∀φ,Trace (inverseRadiusRay h φ) 1 m M C)
    (I : Integrable (fullQuad g q) diskMeasure):
    Tendsto (fun p:ℝ=>fullPhysicalArea p h g q-2*π/p)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π+fullAreaDefect g q 1)) := by
  have V:=full_ray_finite_part H T
  have D:=true_full_defect_limit H I ((T 0).lower_pos.trans_le ((T 0).rim.1.trans (T 0).rim.2))
    (fun φ t X=>(T φ).val t (Ioo_subset_Ioc_self X) |>.2)
  apply (V.add D).congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  rw [actual_full_cut_split P (T 0).lower_pos H I (fun φ t X=>(T φ).val t (Ioo_subset_Ioc_self X) |>.1)]
  ring

#print axioms actual_nonradial_physical_finite_part
end AdS4CFT3.DiskQES.Harmonic
