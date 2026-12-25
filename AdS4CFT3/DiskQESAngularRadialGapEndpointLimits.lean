import AdS4CFT3.DiskQESAngularGeneralRadialStateCurrent

/-!
# Exact radial saturation tends to zero at both physical endpoints

For every measured radial L² source, the localized tail
energy provides the genuine Cauchy-Schwarz estimate
  |J(t)|² ≤ ε²(1−t) ∫_t^1 |F|² .
The actual saturation fraction t²J²/p is then bounded
by ε² t⁴/(1+t) times the localized tail norm squared.
At the conformal rim t⁴ forces zero and at the axis
the true localized integral tends to zero, unlike the
cruder full norm bound. Consequently the physical gap
extends continuously to the closed interval with
endpoint values exactly one.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def radialTailEnergy (F : ℝ→ℝ) (t : ℝ):ℝ:=∫x in t..1,F x^2

theorem radial_tail_energy_interval_nonneg {F : ℝ→ℝ} {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    0≤radialTailEnergy F t := by
  unfold radialTailEnergy
  rw [intervalIntegral.integral_of_le T.2]
  exact integral_nonneg fun _=>sq_nonneg _

theorem radial_tail_energy_continuousOn {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F):
    ContinuousOn (radialTailEnergy F) (Icc (0:ℝ) 1) := by
  have I:IntervalIntegrable (fun x=>F x^2) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr S.sourceL2.integrable_sq
  have C:ContinuousOn (fun t=>∫x in 1..t,F x^2) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
      I (a:=(1:ℝ)) right_mem_uIcc
  apply C.neg.congr
  intro t T
  unfold radialTailEnergy
  exact (intervalIntegral.integral_symm 1 t)

theorem radial_tail_current_local_sq_bound {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (radialAffineStateCurrent eps F t)^2≤eps^2*(1-t)*radialTailEnergy F t := by
  let μ:=volume.restrict (Ioo t 1)
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have J:MemLp F 2 μ:=by
    -- actual restriction of the supplied physical depth L² force
    exact S.sourceL2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left T.1.le) le_rfl)
  have G:MemLp (fun _ : ℝ=>(1:ℝ)) 2 μ:=memLp_const _
  have B:=integral_real_cauchy_sq J G
  have M:μ.real univ=1-t:=by simp [μ,Measure.real,Real.volume_Ioo,sub_nonneg.mpr T.2.le]
  simp only [mul_one,one_pow,integral_const,smul_eq_mul,mul_one,M] at B
  unfold radialAffineStateCurrent radialTailEnergy
  rw [mul_pow,neg_sq,intervalIntegral.integral_of_le T.2.le,integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le T.2.le,integral_Ioc_eq_integral_Ioo]
  have Y:=mul_le_mul_of_nonneg_left B (sq_nonneg eps)
  nlinarith only [Y]

def radialActualSaturation (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ:=
  t^2*(radialAffineStateCurrent eps F t)^2/radialWeight t

theorem radial_actual_saturation_nonneg (eps : ℝ) (F : ℝ→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    0≤radialActualSaturation eps F t:=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le

theorem radial_actual_saturation_local_bound {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialActualSaturation eps F t≤eps^2*t^4/(1+t)*radialTailEnergy F t := by
  have P:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have Q:0<1+t:=by linarith only [T.1]
  have J:=radial_tail_current_local_sq_bound S eps T
  unfold radialActualSaturation
  apply (div_le_iff₀ P).mpr
  have A:eps^2*t^4/(1+t)*radialTailEnergy F t*radialWeight t=
      t^2*(eps^2*(1-t)*radialTailEnergy F t):=by
    unfold radialWeight ang
    field_simp [Q.ne',T.1.ne']
    ring
  rw [A]
  exact mul_le_mul_of_nonneg_left J (sq_nonneg t)

theorem radial_saturation_axis_limit {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F) (eps : ℝ):
    Tendsto (radialActualSaturation eps F) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have C:=radial_tail_energy_continuousOn S
  have V:ContinuousWithinAt (radialTailEnergy F) (Iio (1:ℝ)) 1:=by
    apply (C 1 (by norm_num)).mono_of_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x X
    exact Ioo_subset_Icc_self X
  have H:radialTailEnergy F 1=0:=by unfold radialTailEnergy;simp
  have L:Tendsto (radialTailEnergy F) (𝓝[<] (1:ℝ)) (𝓝 0):=H ▸ V.tendsto
  have B:ContinuousAt (fun t:ℝ=>eps^2*t^4/(1+t)) 1:=by fun_prop (disch:=norm_num)
  have U:Tendsto (fun t:ℝ=>eps^2*t^4/(1+t)*radialTailEnergy F t) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa only [mul_zero] using (B.tendsto.mono_left nhdsWithin_le_nhds).mul L
  apply squeeze_zero' _ _ U
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
    exact radial_actual_saturation_nonneg eps F T
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
    exact radial_actual_saturation_local_bound S eps T

theorem radial_saturation_rim_limit {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ):
    Tendsto (radialActualSaturation eps F) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have C:=radial_tail_energy_continuousOn S
  have V:ContinuousWithinAt (radialTailEnergy F) (Ioi (0:ℝ)) 0:=by
    apply (C 0 (by norm_num)).mono_of_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x X
    exact Ioo_subset_Icc_self X
  have B:ContinuousAt (fun t:ℝ=>eps^2*t^4/(1+t)) 0:=by fun_prop (disch:=norm_num)
  have U:Tendsto (fun t:ℝ=>eps^2*t^4/(1+t)*radialTailEnergy F t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [zero_pow (by decide : (4:ℕ)≠0),mul_zero,zero_div,zero_mul] using
      (B.tendsto.mono_left nhdsWithin_le_nhds).mul V.tendsto
  apply squeeze_zero' _ _ U
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    exact radial_actual_saturation_nonneg eps F T
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    exact radial_actual_saturation_local_bound S eps T

#print axioms radial_saturation_axis_limit
#print axioms radial_saturation_rim_limit
end AdS4CFT3.DiskQES.Angular
