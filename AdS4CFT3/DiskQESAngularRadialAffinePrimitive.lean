import AdS4CFT3.DiskQESAngularRadialAffineSlopeEnergy
import AdS4CFT3.DiskQESAngularInfiniteClosedGraph

/-!
# Actual nonlinear radial height with vacuum-rim and axial traces
Integrate the genuine small-source nonlinear radial slope
from the physical conformal rim, retaining its finite
axis value on the closed chart. The actual height is
continuous, has the exact physical derivative in the
interior, and is quantitatively bounded by the actual
source-dependent slope energy scale L. Its conformal
height behaves cubically, sufficient for the genuine
direct physical-z cutoff rather than an auxiliary cutoff.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialAffinePrimitive (eps : ℝ) (F : ℝ→ℝ) (t : ℝ):ℝ :=
  ∫x in (0:ℝ)..infinitePhysicalClamp t,radialAffineChartSlope eps F x

theorem radial_affine_primitive_continuous {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    Continuous (radialAffinePrimitive eps F) := by
  have C:ContinuousOn (fun t=>∫x in 0..t,radialAffineChartSlope eps F x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval'
      (radial_affine_actual_slope_interval_integrable S) (a:=(0:ℝ)) left_mem_uIcc
  have V:Continuous infinitePhysicalClamp:=by unfold infinitePhysicalClamp;fun_prop
  rw [←continuousOn_univ]
  exact C.comp V.continuousOn (fun t _=>infinite_clamp_mem t)

theorem radial_affine_primitive_derivative {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (radialAffinePrimitive eps F) (radialAffineNonlinearSlope eps F t) t := by
  have C:ContinuousAt (radialAffineChartSlope eps F) t:=by
    apply (radial_affine_nonlinear_slope_differentiable S T).continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact radial_affine_chart_slope_interior X
  have I:IntervalIntegrable (radialAffineChartSlope eps F) volume 0 t:=
    (radial_affine_actual_slope_interval_integrable S).mono_set (by
      rw [uIcc_of_le T.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right T.2.le)
  have A:=intervalIntegral.integral_hasDerivAt_right I
    (radial_affine_chart_slope_measurable S).stronglyMeasurable.stronglyMeasurableAtFilter C
  rw [radial_affine_chart_slope_interior T] at A
  apply A.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold radialAffinePrimitive infinitePhysicalClamp
  rw [min_eq_right X.2.le,max_eq_right X.1.le]

theorem radial_affine_primitive_interior_value {eps : ℝ} {F : ℝ→ℝ} {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    radialAffinePrimitive eps F t=∫x in (0:ℝ)..t,radialAffineChartSlope eps F x:=by
  unfold radialAffinePrimitive infinitePhysicalClamp
  rw [min_eq_right T.2,max_eq_right T.1]

theorem radial_affine_slope_total_norm_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F):
    (∫x in Ioo (0:ℝ) 1,‖radialAffineChartSlope eps F x‖)≤2*radialAffineSlopeEnergyScale eps F := by
  let L:=radialAffineSlopeEnergyScale eps F
  have I:=radial_affine_actual_slope_interval_integrable S
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at I
  have KI:IntervalIntegrable (fun x:ℝ=>x^(-(1/2:ℝ))) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntervalIntegrable (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) volume 0 1:=by
    simpa only [sub_self,sub_zero] using ((KI.comp_sub_left 1).symm).const_mul L
  have JD:IntegrableOn (fun x:ℝ=>L*(1-x)^(-(1/2:ℝ))) (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp J
  have M:=setIntegral_mono_on I.norm JD measurableSet_Ioo (fun x X=>radial_affine_actual_slope_global_envelope S X)
  have E:(∫x in Ioo (0:ℝ) 1,L*(1-x)^(-(1/2:ℝ)))=2*L:=by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x:ℝ=>x^(-(1/2:ℝ))) 1]
    norm_num only [sub_self,sub_zero]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ))),one_rpow,Real.zero_rpow (by norm_num : -(1/2:ℝ)+1≠0),sub_zero]
    ring
  exact M.trans_eq E

theorem radial_affine_primitive_uniform_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    |radialAffinePrimitive eps F t|≤2*radialAffineSlopeEnergyScale eps F := by
  have I:=radial_affine_actual_slope_interval_integrable S
  have ID:IntegrableOn (radialAffineChartSlope eps F) (Ioo (0:ℝ) 1) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  have C:Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1:=Ioo_subset_Ioo_right T.2
  rw [radial_affine_primitive_interior_value T,intervalIntegral.integral_of_le T.1,integral_Ioc_eq_integral_Ioo,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_set ID.norm (ae_of_all _ fun x=>norm_nonneg (radialAffineChartSlope eps F x)) (ae_of_all _ C)).trans
      (radial_affine_slope_total_norm_bound S))

theorem radial_affine_primitive_uv_bound {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1):
    |radialAffinePrimitive eps F t|≤16*radialAffineSlopeEnergyScale eps F*t^3 := by
  let L:=radialAffineSlopeEnergyScale eps F
  have L0:0≤L:=radial_affine_slope_energy_scale_nonneg S
  by_cases E:t≤1/2
  · have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=2*L*t^2)
      (f:=radialAffineChartSlope eps F) (fun x X=>by
        rw [uIoc_of_le T.1] at X
        have X0:x∈Ioo (0:ℝ) 1:=⟨X.1,X.2.trans_lt (E.trans_lt (by norm_num))⟩
        have W:=radial_affine_actual_slope_uv_bound S X0 (X.2.trans E)
        exact W.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ X.1.le X.2 2) (by positivity)))
    rw [sub_zero,abs_of_nonneg T.1,Real.norm_eq_abs] at A
    rw [radial_affine_primitive_interior_value T]
    nlinarith only [A,mul_nonneg L0 (pow_nonneg T.1 3)]
  · have A:=radial_affine_primitive_uniform_bound S T
    have B:(1/2:ℝ)^3≤t^3:=pow_le_pow_left₀ (by norm_num) (le_of_not_ge E) 3
    have C:=mul_le_mul_of_nonneg_left B (by positivity : 0≤16*L)
    nlinarith only [A,C]

theorem radial_affine_primitive_rim_zero (eps : ℝ) (F : ℝ→ℝ):
    radialAffinePrimitive eps F 0=0:=by
  unfold radialAffinePrimitive infinitePhysicalClamp
  simp

#print axioms radial_affine_primitive_derivative
#print axioms radial_affine_primitive_uv_bound
end AdS4CFT3.DiskQES.Angular
