import AdS4CFT3.DiskQESAngularOptimalDualInverseFiniteArea

/-!
# True finite physical inverse area implies global L¹ weighted gradient
At physical depth 0<t≤1, the exact nonlinear area
density dominates sqrt(r²+a²)−1. Therefore an actual
finite-area inverse field has both genuine weighted
components in L¹ globally on the physical disk,
even without a square-integrable inverse. On every
interior strip t≥η>0 its saturated total-variation
capacity is also integrable. This is the actual finite
variation regularity of the optimal current inverse;
it is explicitly weaker than the full L² primal
energy condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_area_primal_density_L1_bound {t : ℝ} (T : 0<t) (T1 : t≤1) (r a : ℝ):
    sqrt (r^2+a^2)≤exactAreaPrimalDensity t r a+1 := by
  let R:=sqrt (1+t^2*(r^2+a^2))
  let S:=sqrt (1+(r^2+a^2))
  have R0:0≤R:=sqrt_nonneg _
  have S0:0≤S:=sqrt_nonneg _
  have R2:R^2=1+t^2*(r^2+a^2):=sq_sqrt (by positivity)
  have S2:S^2=1+(r^2+a^2):=sq_sqrt (by positivity)
  have T2:t^2≤1:=by nlinarith only [mul_nonneg T.le (sub_nonneg.mpr T1)]
  have RS:R≤S:=sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_right T2 (show 0≤r^2+a^2 by positivity)])
  have E:exactAreaPrimalDensity t r a=(r^2+a^2)/(1+R):=by
    unfold exactAreaPrimalDensity
    change (R-1)/t^2=_
    field_simp [T.ne',(show 0<1+R by positivity).ne']
    nlinarith only [R2]
  have F:(r^2+a^2)/(1+S)=S-1:=by
    field_simp [(show 0<1+S by positivity).ne']
    nlinarith only [S2]
  have G:S-1≤exactAreaPrimalDensity t r a:=by
    rw [E,←F]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [RS])
  exact (sqrt_le_sqrt (by linarith only [S2] : r^2+a^2≤1+(r^2+a^2))).trans
    (show S≤exactAreaPrimalDensity t r a+1 by linarith only [G])

theorem actual_dual_inverse_component_L1_of_finite_area {j : DiskEnergyHilbert}
    (I : Integrable (actualDualInverseAreaDensity j) diskMeasure) (i : Fin 2):
    Integrable (actualDualInverseComponent j i) diskMeasure := by
  apply (I.add (integrable_const (1:ℝ))).mono' (actual_dual_inverse_component_measurable j i).aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  let r:=actualDualInverseComponent j 0 x
  let a:=actualDualInverseComponent j 1 x
  have A:sqrt (r^2+a^2)≤actualDualInverseAreaDensity j x+1:=actual_area_primal_density_L1_bound X.1 X.2.le r a
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |r|≤_
    have B:|r|≤sqrt (r^2+a^2):=by
      apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
      rw [sq_abs,sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg a]
    exact B.trans A
  · change |a|≤_
    have B:|a|≤sqrt (r^2+a^2):=by
      apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
      rw [sq_abs,sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg r]
    exact B.trans A

def actualDualInverseCapacityDensity (j : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  sqrt ((actualDualInverseComponent j 0 x)^2+(actualDualInverseComponent j 1 x)^2)/x.1

theorem actual_dual_inverse_capacity_integrable_on_interior {j : DiskEnergyHilbert}
    (I : Integrable (actualDualInverseAreaDensity j) diskMeasure) {a : ℝ} (A : 0<a):
    Integrable (actualDualInverseCapacityDensity j) (diskMeasure.restrict {x:ℝ×ℝ | a≤x.1}) := by
  let μ:=diskMeasure.restrict {x:ℝ×ℝ | a≤x.1}
  have J:Integrable (fun x=>(actualDualInverseAreaDensity j x+1)/a) μ:=
    ((I.add (integrable_const (1:ℝ))).div_const a).mono_measure Measure.restrict_le_self
  have R:=actual_dual_inverse_component_measurable j 0
  have T:=actual_dual_inverse_component_measurable j 1
  have C:AEStronglyMeasurable (actualDualInverseCapacityDensity j) diskMeasure:=
    ((continuous_sqrt.measurable.comp_aemeasurable ((R.pow_const (2:ℕ)).add (T.pow_const (2:ℕ)))).div
      measurable_fst.aemeasurable).aestronglyMeasurable
  apply J.mono' (C.mono_measure Measure.restrict_le_self)
  have E:∀ᵐx ∂μ,x.1∈Ioo (0:ℝ) 1:=ae_mono Measure.restrict_le_self ae_actual_depth
  have B:∀ᵐx ∂μ,x∈{x:ℝ×ℝ | a≤x.1}:=ae_restrict_mem (measurableSet_le measurable_const measurable_fst)
  filter_upwards [E,B] with x X T0
  let q:=sqrt ((actualDualInverseComponent j 0 x)^2+(actualDualInverseComponent j 1 x)^2)
  have F:q≤actualDualInverseAreaDensity j x+1:=actual_area_primal_density_L1_bound X.1 X.2.le _ _
  change ‖q/x.1‖≤(actualDualInverseAreaDensity j x+1)/a
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sqrt_nonneg _) X.1.le)]
  exact (div_le_div_of_nonneg_left (sqrt_nonneg _) A T0).trans
    (div_le_div_of_nonneg_right F A.le)

#print axioms actual_dual_inverse_component_L1_of_finite_area
#print axioms actual_dual_inverse_capacity_integrable_on_interior
end AdS4CFT3.DiskQES.Angular
