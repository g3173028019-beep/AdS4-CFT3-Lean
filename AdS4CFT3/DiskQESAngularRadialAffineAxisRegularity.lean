import AdS4CFT3.DiskQESAngularRadialAffineAxisCurrentDecay
import AdS4CFT3.DiskQESAngularRadialAffinePhysicalGraph

/-!
# Actual axial regularity of the small-source exact nonlinear radial solution
For ordinary actual L² radial source the stronger local
tail estimate yields sqrt(1−t) v′→0 and p(v′)²→0 at
the physical axis, while the actual height is continuous.
If the supplied source is additionally continuous at the
axis, the genuine current divided by (1−t) approaches
−εF(1) by the one-sided derivative of its tail integral.
Then the actual nonlinear slope tends to −εF(1)/2.
These are explicit stronger tip statements; without
endpoint regularity the ordinary L² solution need not
have a finite pointwise t-derivative at the axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem radial_affine_axis_scaled_slope_zero {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (fun t=>sqrt (1-t)*deriv (radialAffinePrimitive eps F) t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have L:=radial_affine_current_axis_scaled_zero S
  have G:=continuous_sqrt.continuousAt (x:=(1:ℝ)) |>.tendsto |>.comp (radial_affine_exact_gap_axis_limit S)
  rw [sqrt_one] at G
  have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=continuous_id.continuousAt.continuousWithinAt.tendsto
  have M:Tendsto (fun _:ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have A:=M.add Z
  have K:=((L.mul (Z.pow 2)).div (A.mul G) (by norm_num))
  norm_num at K
  apply K.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  change (radialAffineStateCurrent eps F t/sqrt (1-t))*t^2/
    ((1+t)*sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t)))=
    sqrt (1-t)*deriv (radialAffinePrimitive eps F) t
  rw [(radial_affine_primitive_derivative S T).deriv]
  unfold radialAffineNonlinearSlope exactRadialInverseSlope radialWeight ang
  rw [show 1-t^2=(1-t)*(1+t) by ring]
  have H:0<sqrt (1-t):=sqrt_pos.mpr (sub_pos.mpr T.2)
  have G0:0<sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t)):=
    sqrt_pos.mpr (small_radial_affine_actual_gap_pos S T)
  field_simp [T.1.ne',(sub_pos.mpr T.2).ne',(show 0<1+t by linarith only [T.1]).ne',H.ne',G0.ne']
  rw [sq_sqrt (sub_nonneg.mpr T.2.le)]

theorem radial_affine_axis_weighted_energy_zero {eps : ℝ} {F : ℝ→ℝ}
    (S : SmallRadialAffineState eps F):
    Tendsto (fun t=>radialWeight t*(deriv (radialAffinePrimitive eps F) t)^2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have L:=radial_affine_current_axis_scaled_zero S
  have G:=radial_affine_exact_gap_axis_limit S
  have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=continuous_id.continuousAt.continuousWithinAt.tendsto
  have M:Tendsto (fun _:ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have K:=((L.pow 2).mul (Z.pow 2)).div ((M.add Z).mul G) (by norm_num)
  norm_num at K
  apply K.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  change (radialAffineStateCurrent eps F t/sqrt (1-t))^2*t^2/
    ((1+t)*exactRadialCurrentGap t (radialAffineStateCurrent eps F t))=
    radialWeight t*(deriv (radialAffinePrimitive eps F) t)^2
  rw [(radial_affine_primitive_derivative S T).deriv]
  unfold radialAffineNonlinearSlope
  rw [exact_radial_current_inverse_energy T (small_radial_affine_actual_gap_pos S T),div_pow,sq_sqrt (sub_nonneg.mpr T.2.le)]
  unfold radialWeight ang
  rw [show 1-t^2=(1-t)*(1+t) by ring]
  field_simp [T.1.ne',(sub_pos.mpr T.2).ne',(show 0<1+t by linarith only [T.1]).ne',
    (small_radial_affine_actual_gap_pos S T).ne'] <;>ring

theorem radial_affine_axis_current_average {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (C : ContinuousAt F 1):
    Tendsto (fun t=>radialAffineStateCurrent eps F t/(1-t)) (𝓝[<] (1:ℝ)) (𝓝 (-eps*F 1)) := by
  have I:IntervalIntegrable F volume 1 1:=IntervalIntegrable.refl
  have J:=intervalIntegral.integral_hasDerivAt_left I
    S.sourceMeasurable.stronglyMeasurable.stronglyMeasurableAtFilter C
  have A:HasDerivAt (radialAffineStateCurrent eps F) (eps*F 1) 1:=(J.const_mul (-eps)).congr_deriv (by ring)
  have L:=(A.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).neg
  rw [show -(eps*F 1)= -eps*F 1 by ring] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with t (T:t<1)
  change -(_root_.slope (radialAffineStateCurrent eps F) 1 t)=_
  rw [slope_def_field,show radialAffineStateCurrent eps F 1=0 by simp [radialAffineStateCurrent],sub_zero]
  field_simp [(sub_pos.mpr T).ne',(sub_ne_zero.mpr T.ne)] <;>ring

theorem radial_affine_axis_finite_slope {eps : ℝ} {F : ℝ→ℝ} (S : SmallRadialAffineState eps F)
    (C : ContinuousAt F 1):
    Tendsto (deriv (radialAffinePrimitive eps F)) (𝓝[<] (1:ℝ)) (𝓝 (-eps*F 1/2)) := by
  have L:=radial_affine_axis_current_average S C
  have G:=continuous_sqrt.continuousAt (x:=(1:ℝ)) |>.tendsto |>.comp (radial_affine_exact_gap_axis_limit S)
  rw [sqrt_one] at G
  have Z:Tendsto (fun t:ℝ=>t) (𝓝[<] (1:ℝ)) (𝓝 1):=continuous_id.continuousAt.continuousWithinAt.tendsto
  have M:Tendsto (fun _:ℝ=>(1:ℝ)) (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_const_nhds
  have K:=((L.mul (Z.pow 2)).div ((M.add Z).mul G) (by norm_num))
  norm_num at K
  have K0:Tendsto (fun t=>radialAffineStateCurrent eps F t/(1-t)*t^2/
      ((1+t)*sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t))))
      (𝓝[<] (1:ℝ)) (𝓝 (-eps*F 1/2)):=by convert K using 1 <;>simp [Pi.div_apply,neg_mul]
  apply K0.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  change radialAffineStateCurrent eps F t/(1-t)*t^2/
    ((1+t)*sqrt (exactRadialCurrentGap t (radialAffineStateCurrent eps F t)))=
    deriv (radialAffinePrimitive eps F) t
  rw [(radial_affine_primitive_derivative S T).deriv]
  unfold radialAffineNonlinearSlope exactRadialInverseSlope radialWeight ang
  rw [show 1-t^2=(1-t)*(1+t) by ring]
  field_simp [T.1.ne',(sub_pos.mpr T.2).ne',(show 0<1+t by linarith only [T.1]).ne',
    (sqrt_pos.mpr (small_radial_affine_actual_gap_pos S T)).ne'] <;>ring

#print axioms radial_affine_axis_scaled_slope_zero
#print axioms radial_affine_axis_weighted_energy_zero
#print axioms radial_affine_axis_finite_slope
end AdS4CFT3.DiskQES.Angular
