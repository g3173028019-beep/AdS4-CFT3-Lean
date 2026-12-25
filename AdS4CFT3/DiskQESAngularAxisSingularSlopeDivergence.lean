import AdS4CFT3.DiskQESAngularAxisSingularTrialAdmissible

/-!
# Actual finite-energy trial has unbounded scaled slope on positive physical measure
For the admissible axis-singular graph the exact scaled
slope multiplied by sqrt(1−t) tends to 1/8 at the
degenerating physical axis. Thus the exact scaled slope
diverges, not merely at a measure-zero endpoint:
for every finite bound it exceeds that bound on an
actual product annulus of strictly positive physical
disk measure. This prevents any uniform pointwise
scaled-gradient bound for the entire weak physical
energy space, while remaining compatible with finite
weighted energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def axisSingularScaledSlope (t : ℝ):ℝ:=
  t^2*radialWeight t*(deriv axisSingularRadialHeight t)^2

theorem axis_singular_scaled_slope_coefficient :
    Tendsto (fun t=>sqrt (1-t)*axisSingularScaledSlope t) (𝓝[<] (1:ℝ)) (𝓝 (1/8)) := by
  have C:Continuous (fun t:ℝ=>(1+t)*t^4*(axisSingularDerivativeCoefficient t)^2):=by
    unfold axisSingularDerivativeCoefficient
    fun_prop
  have L:=C.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left
    (show (𝓝[<] (1:ℝ))≤𝓝 1 from nhdsWithin_le_nhds)
  have E:(1+(1:ℝ))*1^4*(axisSingularDerivativeCoefficient 1)^2=1/8:=by
    norm_num [axisSingularDerivativeCoefficient]
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  exact (axis_singular_radial_trial_scaled_slope_polynomial T 0).symm

theorem axis_singular_actual_scaled_slope_diverges :
    Tendsto axisSingularScaledSlope (𝓝[<] (1:ℝ)) atTop := by
  have C:Continuous (fun t:ℝ=>sqrt (1-t)):=continuous_sqrt.comp (continuous_const.sub continuous_id)
  have L:=C.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left
    (show (𝓝[<] (1:ℝ))≤𝓝 1 from nhdsWithin_le_nhds)
  have E:sqrt (1-(1:ℝ))=0:=by norm_num
  rw [E] at L
  have L0:Tendsto (fun t:ℝ=>sqrt (1-t)) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨L,?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
    exact sqrt_pos.mpr (sub_pos.mpr T.2)
  have J:= (tendsto_inv_nhdsGT_zero.comp L0).atTop_mul_pos
    (show 0<(1/8:ℝ) by norm_num) axis_singular_scaled_slope_coefficient
  apply J.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  change (sqrt (1-t))⁻¹*(sqrt (1-t)*axisSingularScaledSlope t)=_
  field_simp [(sqrt_pos.mpr (sub_pos.mpr T.2)).ne']

theorem axis_singular_scaled_slope_no_ae_disk_bound (C : ℝ):
    ¬(∀ᵐx ∂diskMeasure,axisSingularScaledSlope x.1≤C) := by
  intro A
  have E:∀ᶠt:ℝ in 𝓝[<] (1:ℝ),C+1≤axisSingularScaledSlope t:=
    (tendsto_atTop.1 axis_singular_actual_scaled_slope_diverges) (C+1)
  obtain ⟨a,A0,A1⟩:=(mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp E
  let b:=max (0:ℝ) a
  have B0:0≤b:=le_max_left _ _
  have B1:b<1:=max_lt zero_lt_one A0
  have Z:diskMeasure {x:ℝ×ℝ | ¬axisSingularScaledSlope x.1≤C}=0:=ae_iff.mp A
  have L:Ioo b 1 ×ˢ Ioc (0:ℝ) (2*π)⊆{x:ℝ×ℝ | ¬axisSingularScaledSlope x.1≤C}:=by
    intro x X
    have J:x.1∈Ioo a 1:=⟨(le_max_right _ _).trans_lt X.1.1,X.1.2⟩
    have N:C+1≤axisSingularScaledSlope x.1:=A1 J
    exact not_le.mpr (by linarith only [N])
  have M:=measure_mono_null L Z
  change (RadialChartMeasure.prod fullCircleVolume) (Ioo b 1 ×ˢ Ioc (0:ℝ) (2*π))=0 at M
  rw [Measure.prod_prod] at M
  have I0:RadialChartMeasure (Ioo b 1)=ENNReal.ofReal (1-b):=by
    unfold RadialChartMeasure
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left (Ioo_subset_Ioo_left B0),Real.volume_Ioo]
  have I1:fullCircleVolume (Ioc (0:ℝ) (2*π))=ENNReal.ofReal (2*π):=by
    unfold fullCircleVolume
    rw [Measure.restrict_apply measurableSet_Ioc,inter_self,Real.volume_Ioc,sub_zero]
  rw [I0,I1] at M
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr B1)).ne' (ENNReal.ofReal_pos.mpr (by positivity : 0<2*π)).ne') M

theorem actual_axis_singular_weighted_trial_no_scaled_slope_bound (C : ℝ):
    let u:=diskEnergyVector axis_singular_physical_trial_admissible
    ¬(∀ᵐx ∂diskMeasure,x.1^2*((u 0 x)^2+(u 1 x)^2)≤C) := by
  dsimp only
  intro A
  let H:=axis_singular_physical_trial_admissible
  let u:=diskEnergyVector H
  have R:((u 0):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedR axisSingularPhysicalTrial:=(physical_weighted_R_memLp H).coeFn_toLp
  have B:((u 1):ℝ×ℝ→ℝ)=ᵐ[diskMeasure] physicalWeightedA axisSingularPhysicalTrial:=(physical_weighted_A_memLp H).coeFn_toLp
  apply axis_singular_scaled_slope_no_ae_disk_bound C
  filter_upwards [R,B,A,ae_actual_depth] with x R0 B0 A0 X
  change x.1^2*((u 0 x)^2+(u 1 x)^2)≤C at A0
  rw [R0,B0] at A0
  unfold physicalWeightedR physicalWeightedA measuredGraphR measuredGraphA at A0
  rw [axis_singular_radial_trial_a,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,mul_pow,
    sq_sqrt (show 0≤radialWeight x.1 from (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le)] at A0
  unfold axisSingularScaledSlope
  change x.1^2*(radialWeight x.1*(graphRadial axisSingularPhysicalTrial x.1 x.2)^2)≤C at A0
  change x.1^2*radialWeight x.1*(graphRadial axisSingularPhysicalTrial x.1 x.2)^2≤C
  nlinarith only [A0]

#print axioms axis_singular_actual_scaled_slope_diverges
#print axioms actual_axis_singular_weighted_trial_no_scaled_slope_bound
end AdS4CFT3.DiskQES.Angular
