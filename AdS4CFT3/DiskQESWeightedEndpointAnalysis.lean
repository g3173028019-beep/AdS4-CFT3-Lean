import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endpoint extension and actual weighted Green primitives

The noncompact harmonic QES forcing has finite one-sided weighted
limits at both physical endpoints. The integration lemmas prove
its full branch integrability by changing only measure-zero values,
and bound the small-rim primitive without imposing support.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

theorem finite_endpoint_continuous_extension {f : ℝ→ℝ} {a b : ℝ}
    (H : ContinuousOn f (Ioo 0 1))
    (A : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a))
    (B : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 b)):
    ContinuousOn (Function.update (Function.update f 0 a) 1 b) (Icc 0 1) := by
  rw [continuousOn_update_iff,continuousOn_update_iff,Icc_sdiff_right,Ico_sdiff_left]
  refine ⟨⟨H,?_⟩,?_⟩
  · exact fun _=>A.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  · rintro -
    refine (B.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact (Function.update_of_ne X.1.ne' _ _).symm

theorem finite_endpoint_integrable {f : ℝ→ℝ} {a b : ℝ}
    (H : ContinuousOn f (Ioo 0 1))
    (A : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a))
    (B : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 b)):
    IntervalIntegrable f volume 0 1 := by
  apply ((finite_endpoint_continuous_extension H A B).intervalIntegrable_of_Icc zero_le_one).congr_uIoo
  intro x X
  rw [uIoo_of_le zero_le_one] at X
  rw [Function.update_of_ne X.2.ne,Function.update_of_ne X.1.ne']

theorem full_primitive_cont {f : ℝ→ℝ} (H : IntervalIntegrable f volume 0 1):
    ContinuousOn (fun t=>∫x in (0:ℝ)..t,f x) (Icc 0 1) := by
  have A:=intervalIntegral.continuousOn_primitive_interval' (a:=0) H left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at A

theorem full_tail_cont {f : ℝ→ℝ} (H : IntervalIntegrable f volume 0 1):
    ContinuousOn (fun t=>∫x in t..(1:ℝ),f x) (Icc 0 1) := by
  have A:=intervalIntegral.continuousOn_primitive_interval' (a:=1) H right_mem_uIcc
  rw [uIcc_of_le zero_le_one] at A
  have E:(fun t=>∫x in t..(1:ℝ),f x)=(fun t=> -(∫x in (1:ℝ)..t,f x)):=by
    funext t;rw [intervalIntegral.integral_symm]
  rw [E];exact A.neg

theorem endpoint_closed_rim_limit {f : ℝ→ℝ} (H : ContinuousOn f (Icc 0 1)):
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := by
  have A:ContinuousWithinAt f (Icc 0 1) 0 := H 0 (by norm_num)
  rw [ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at A
  exact A.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem endpoint_closed_axis_limit {f : ℝ→ℝ} (H : ContinuousOn f (Icc 0 1)):
    Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) := by
  have A:ContinuousWithinAt f (Icc 0 1) 1 := H 1 (by norm_num)
  rw [ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at A
  exact A.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem weighted_primitive_rim_small {f : ℝ→ℝ} (H : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun t:ℝ=>(∫x in (0:ℝ)..t,f x)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε E
  have J:∀ᶠ t in 𝓝[>] (0:ℝ),‖f t‖<ε/2:=by
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp H (ε/2) (by positivity)
  obtain ⟨a,A,B⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp J
  filter_upwards [Ioo_mem_nhdsGT A] with t T
  have V:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=f) (C:=ε/2) (fun x X=>by
      rw [uIoc_of_le T.1.le] at X
      exact (B ⟨X.1,X.2.trans_lt T.2⟩).le)
  rw [sub_zero,abs_of_pos T.1] at V
  rw [dist_zero_right,norm_div,Real.norm_of_nonneg T.1.le]
  apply (div_lt_iff₀ T.1).mpr
  exact V.trans_lt (by nlinarith only [mul_pos E T.1])

#print axioms finite_endpoint_integrable
#print axioms weighted_primitive_rim_small
end AdS4CFT3.DiskQES.Angular
