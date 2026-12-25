import AdS4CFT3.DiskQESAngularRadialAffineCurrentClosedTrace

/-!
# Actual L² radial source gives stronger nonlinear axis current decay
The natural tail current not only vanishes as sqrt(1−t)
under the global source norm: the local tail L² energy
also vanishes as the physical axis is approached. The true
current is therefore o(sqrt(1−t)). This yields an actual
unit inverse-current gap at the degenerate axis, before
assuming continuity of the source at the endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_radial_local_tail_cauchy {F : ℝ→ℝ}
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (∫s in t..1,F s)^2≤(∫s in Ioo t 1,F s^2)*(1-t) := by
  let μ:=volume.restrict (Ioo t 1)
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have J:MemLp F 2 μ:=F0.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left T.1.le) le_rfl)
  have G:MemLp (fun _ : ℝ=>(1:ℝ)) 2 μ:=memLp_const _
  have B:=integral_real_cauchy_sq J G
  have M:μ.real univ=1-t:=by simp [μ,Measure.real,Real.volume_Ioo,sub_nonneg.mpr T.2.le]
  simp only [mul_one,one_pow,integral_const,smul_eq_mul,mul_one,M] at B
  rw [intervalIntegral.integral_of_le T.2.le,integral_Ioc_eq_integral_Ioo]
  exact B

theorem physical_tail_integral_continuousOn_closed {f : ℝ→ℝ} (I : IntervalIntegrable f volume 0 1):
    ContinuousOn (fun t=>∫x in t..1,f x) (Icc (0:ℝ) 1) := by
  have C:ContinuousOn (fun t=>∫x in 0..t,f x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' I
      (a:=(0:ℝ)) left_mem_uIcc
  have M:ContinuousOn (fun t=>(∫x in (0:ℝ)..1,f x)-(∫x in 0..t,f x)) (Icc (0:ℝ) 1):=
    continuousOn_const.sub C
  apply M.congr
  intro t T
  have I0:IntervalIntegrable f volume 0 t:=I.mono_set (by
    rw [uIcc_of_le T.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc_right T.2)
  have I1:IntervalIntegrable f volume t 1:=I.mono_set (by
    rw [uIcc_of_le T.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left T.1)
  have E:=intervalIntegral.integral_add_adjacent_intervals I0 I1
  rw [←E]
  ring

theorem actual_radial_local_tail_energy_axis_zero {F : ℝ→ℝ}
    (F0 : MemLp F 2 (volume.restrict (Ioo (0:ℝ) 1))):
    Tendsto (fun t=>∫x in Ioo t 1,F x^2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have I:IntervalIntegrable (fun x=>F x^2) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr F0.integrable_sq
  have C:=physical_tail_integral_continuousOn_closed I
  have L:=(C 1 ⟨zero_le_one,le_rfl⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT zero_lt_one)))
  have E: Tendsto (fun t=>∫x in t..1,F x^2) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using L
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  rw [intervalIntegral.integral_of_le T.2.le,integral_Ioc_eq_integral_Ioo]

theorem radial_affine_current_axis_scaled_zero {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (fun t=>radialAffineStateCurrent eps F t/sqrt (1-t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have L:=actual_radial_local_tail_energy_axis_zero S.sourceL2
  have J:=continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.tendsto |>.comp L
  have H:=J.const_mul eps
  rw [sqrt_zero,mul_zero] at H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ H
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  let K:=∫s in Ioo t 1,F s^2
  have K0:0≤K:=integral_nonneg fun _=>sq_nonneg _
  have R:=actual_radial_local_tail_cauchy S.sourceL2 T
  have G0:0<sqrt (1-t):=sqrt_pos.mpr (sub_pos.mpr T.2)
  have W:|∫s in t..1,F s|≤sqrt K*sqrt (1-t):=by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,sq_sqrt K0,sq_sqrt (sub_nonneg.mpr T.2.le)]
    exact R
  rw [Real.norm_eq_abs,abs_div,abs_of_pos G0]
  unfold radialAffineStateCurrent
  rw [abs_mul,abs_neg,abs_of_nonneg S.epsNonneg]
  apply (div_le_iff₀ G0).mpr
  change eps*|∫s in t..1,F s|≤eps*sqrt K*sqrt (1-t)
  exact (mul_le_mul_of_nonneg_left W S.epsNonneg).trans_eq (by ring)

theorem radial_affine_exact_gap_axis_limit {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (fun t=>exactRadialCurrentGap t (radialAffineStateCurrent eps F t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have L:=radial_affine_current_axis_scaled_zero S
  have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=continuous_id.continuousAt.continuousWithinAt.tendsto
  have A0:Tendsto (fun _:ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have A:Tendsto (fun t:ℝ=>1+t) (𝓝[<] (1:ℝ)) (𝓝 2):=by convert A0.add Z using 1 <;>norm_num
  have C:=((Z.pow 4).mul (L.pow 2)).div A (by norm_num)
  have B:Tendsto (fun t=>t^4*(radialAffineStateCurrent eps F t/sqrt (1-t))^2/(1+t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    convert C using 1 <;>simp [Pi.div_apply]
  have M:Tendsto (fun _ :ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have E:=M.sub B
  rw [sub_zero] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  unfold exactRadialCurrentGap radialWeight ang
  rw [div_pow,sq_sqrt (sub_nonneg.mpr T.2.le)]
  rw [show 1-t^2=(1-t)*(1+t) by ring]
  field_simp [T.1.ne',(sub_pos.mpr T.2).ne',(show 0<1+t by linarith only [T.1]).ne'] <;>ring

#print axioms radial_affine_current_axis_scaled_zero
#print axioms radial_affine_exact_gap_axis_limit
end AdS4CFT3.DiskQES.Angular
