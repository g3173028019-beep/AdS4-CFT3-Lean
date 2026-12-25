import AdS4CFT3.DiskQESNonradialPhysicalCutoff
import AdS4CFT3.DiskQESRoughCutoffThreeHalvesTrace

/-!
# Actual nonradial physical cutoff for the weaker energy-controlled trace
The true measured graph height may only have uniform
O(t^(3/2)) rim control rather than a classical uniform
cubic expansion. The positive inverse-radius ray then
has the same universal finite part by the verified
rough-cutoff band estimate, uniformly in angle. Actual
Fubini and dominated convergence integrate the ray
limit; the integrable exact Gram defect supplies the
non-polynomial finite area. No assumption of classical
derivatives or of a unique cutoff ray crossing enters.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open RoughCutoff

theorem actual_nonradial_half_trace_ray_finite_part {h : ℝ×ℝ→ℝ} (H : Measurable h)
    {m M C : ℝ} (T : ∀φ,ThreeHalvesTrace (inverseRadiusRay h φ) m M C):
    Tendsto (fun p:ℝ=>fullVacuumCut p h-2*π/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun p φ=>ray p (inverseRadiusRay h φ)-1/p
  let A:=2*C*M*sqrt M/m^2
  have M0:=zero_lt_one.trans_le (T 0).rim.2
  have A0:0≤A:=div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (T 0).curvature) M0.le) (sqrt_nonneg _)) (sq_nonneg _)
  have H1:Tendsto (fun p:ℝ=>∫φ,f p φ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫φ:ℝ,-1 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (fun _=>1+A)
    · exact Eventually.of_forall fun p=>((family_measurable (inverse_radius_family_measurable H) p).sub measurable_const).aestronglyMeasurable
    · have E:∀ᶠp:ℝ in 𝓝[>] 0,p<1:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,E,half_trace_band_eventually (M:=M) (C:=C) (T 0).lower_pos] with p (P:0<p) P1 Z
      apply ae_of_all
      intro φ
      have U:=half_trace_ray_uniform_error P (T φ) Z.1 Z.2
      have D:‖f p φ+1‖≤A*sqrt p:=by simpa [f,A,Real.norm_eq_abs] using U
      have E0:‖f p φ‖≤‖f p φ+1‖+1:=by
        calc
          _=‖(f p φ+1)-1‖:=by ring_nf
          _≤‖f p φ+1‖+‖(1:ℝ)‖:=norm_sub_le _ _
          _=_:=by rw [norm_one]
      have SP:sqrt p≤1:=by simpa using sqrt_le_sqrt P1.le
      linarith only [D,E0,mul_le_mul_of_nonneg_left SP A0]
    · exact integrable_const _
    · exact ae_of_all _ fun φ=>half_trace_ray_limit (T φ)
  have E:(∫φ:ℝ,-1 ∂μ)= -2*π:=by
    unfold μ
    rw [integral_const,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [sub_zero,ENNReal.toReal_ofReal (mul_nonneg zero_le_two pi_pos.le),smul_eq_mul] <;> ring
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
    unfold μ
    rw [integral_const,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc]
    rw [sub_zero,ENNReal.toReal_ofReal (mul_nonneg zero_le_two pi_pos.le),smul_eq_mul] <;> ring
  rw [E0,full_vacuum_ray_identity P (T 0).lower_pos H
    (fun φ t T0=>(T φ).val t (Ioo_subset_Ioc_self T0) |>.1)]

theorem actual_nonradial_three_halves_physical_finite_part {h g q : ℝ×ℝ→ℝ} (H : Measurable h)
    {m M C : ℝ} (T : ∀φ,ThreeHalvesTrace (inverseRadiusRay h φ) m M C)
    (I : Integrable (fullQuad g q) diskMeasure):
    Tendsto (fun p:ℝ=>fullPhysicalArea p h g q-2*π/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π+fullAreaDefect g q 1)) := by
  have V:=actual_nonradial_half_trace_ray_finite_part H T
  have D:=true_full_defect_limit H I (zero_lt_one.trans_le (T 0).rim.2)
    (fun φ t X=>(T φ).val t (Ioo_subset_Ioc_self X) |>.2)
  apply (V.add D).congr'
  filter_upwards [self_mem_nhdsWithin] with p (P:0<p)
  rw [actual_full_cut_split P (T 0).lower_pos H I (fun φ t X=>(T φ).val t (Ioo_subset_Ioc_self X) |>.1)]
  ring

#print axioms actual_nonradial_three_halves_physical_finite_part
end AdS4CFT3.DiskQES.Harmonic
