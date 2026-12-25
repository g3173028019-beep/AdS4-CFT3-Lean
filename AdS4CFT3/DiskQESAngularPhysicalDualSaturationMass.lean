import AdS4CFT3.DiskQESAngularActualDualConvexMix

/-!
# Actual measured mass of saturated dual current points
The saturation indicator of the true L² current is
measurable up to null sets, bounded by one and
integrable on the physical disk. Its nonnegative
integral vanishes exactly when the physical saturation
set is null (after the admissible gap inequality).
The strict convex blending gain can therefore be
integrated without assuming pointwise continuity
of an optimal measured current.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def actualDualSaturationIndicator (j : DiskEnergyHilbert):ℝ×ℝ→ℝ:=
  {x:ℝ×ℝ | actualWeakDualGap j x=0}.indicator (fun _=>1)

def actualDualSaturationMass (j : DiskEnergyHilbert):ℝ:=
  ∫x,actualDualSaturationIndicator j x ∂diskMeasure

theorem actual_dual_saturation_indicator_integrable (j : DiskEnergyHilbert):
    Integrable (actualDualSaturationIndicator j) diskMeasure := by
  have M:NullMeasurableSet {x:ℝ×ℝ | actualWeakDualGap j x=0} diskMeasure:=
    (actual_weak_dual_gap_measurable j).nullMeasurableSet_preimage (measurableSet_singleton (0:ℝ))
  apply (integrable_const (1:ℝ)).mono'
    ((aemeasurable_const.indicator₀ M).aestronglyMeasurable)
  exact ae_of_all _ fun x=>by
    change ‖actualDualSaturationIndicator j x‖≤1
    unfold actualDualSaturationIndicator
    by_cases X:actualWeakDualGap j x=0
    · rw [indicator_of_mem (show x∈{x:ℝ×ℝ | actualWeakDualGap j x=0} from X),Real.norm_eq_abs,abs_one]
    · rw [indicator_of_notMem (show x∉{x:ℝ×ℝ | actualWeakDualGap j x=0} from X),norm_zero]
      norm_num

theorem actual_dual_saturation_indicator_nonneg (j : DiskEnergyHilbert):
    0≤ᵐ[diskMeasure] actualDualSaturationIndicator j := by
  exact ae_of_all _ fun x=>by
    change 0≤actualDualSaturationIndicator j x
    unfold actualDualSaturationIndicator
    exact indicator_nonneg (fun _ _=>(zero_le_one : (0:ℝ)≤1)) x

theorem actual_dual_saturation_mass_nonneg (j : DiskEnergyHilbert):0≤actualDualSaturationMass j :=
  integral_nonneg_of_ae (actual_dual_saturation_indicator_nonneg j)

theorem actual_dual_positive_gap_of_zero_saturation_mass {j : DiskEnergyHilbert} (J : PhysicalDualCurrentAdmissible j)
    (M : actualDualSaturationMass j=0):
    ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x := by
  have Z:actualDualSaturationIndicator j=ᵐ[diskMeasure] 0:=
    (integral_eq_zero_iff_of_nonneg_ae (actual_dual_saturation_indicator_nonneg j)
      (actual_dual_saturation_indicator_integrable j)).mp M
  filter_upwards [J,Z] with x A X
  have B:0≤actualWeakDualGap j x:=sub_nonneg.mpr A
  apply lt_of_le_of_ne B
  intro R
  unfold actualDualSaturationIndicator at X
  rw [indicator_of_mem (show x∈{x:ℝ×ℝ | actualWeakDualGap j x=0} from R.symm)] at X
  exact one_ne_zero X

theorem actual_weak_dual_blend_saturation_gain {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k)
    {δ s : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x)
    (S : 0<s) (S1 : s≤1) (S2 : s≤δ/4):
    ∀ᵐx ∂diskMeasure,actualWeakAreaDualDensity (physicalDualBlend j k s) x+
      sqrt (s*δ)/2*actualDualSaturationIndicator j x≤
      (1-s)*actualWeakAreaDualDensity j x+s*actualWeakAreaDualDensity k x := by
  filter_upwards [J,K,G,physical_dual_blend_representative j k s 0,physical_dual_blend_representative j k s 1,
    ae_actual_depth] with x A B C R T X
  unfold actualDualSaturationIndicator actualWeakAreaDualDensity
  rw [R,T]
  by_cases Z:actualWeakDualGap j x=0
  · rw [indicator_of_mem (show x∈{x:ℝ×ℝ | actualWeakDualGap j x=0} from Z),mul_one]
    have J0:x.1^2*((j 0 x)^2+(j 1 x)^2)=1:=by unfold actualWeakDualGap at Z;linarith only [Z]
    exact actual_area_dual_saturation_strict_gain X.1 X.2.le D S S1 S2 J0 C
  · rw [indicator_of_notMem (show x∉{x:ℝ×ℝ | actualWeakDualGap j x=0} from Z),mul_zero,add_zero]
    exact actual_area_dual_convex_mix_density X.1 S.le S1 A B

theorem actual_weak_dual_cost_saturation_gain {j k : DiskEnergyHilbert}
    (J : PhysicalDualCurrentAdmissible j) (K : PhysicalDualCurrentAdmissible k)
    {δ s : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap k x)
    (S : 0<s) (S1 : s≤1) (S2 : s≤δ/4):
    actualWeakAreaDualCost (physicalDualBlend j k s)+sqrt (s*δ)/2*actualDualSaturationMass j≤
      (1-s)*actualWeakAreaDualCost j+s*actualWeakAreaDualCost k := by
  have U:=actual_weak_area_dual_density_integrable _ (actual_physical_dual_blend_admissible J K S.le S1)
  have V:Integrable (fun x=>sqrt (s*δ)/2*actualDualSaturationIndicator j x) diskMeasure:=
    (actual_dual_saturation_indicator_integrable j).const_mul _
  have A:= (actual_weak_area_dual_density_integrable j J).const_mul (1-s)
  have B:= (actual_weak_area_dual_density_integrable k K).const_mul s
  unfold actualWeakAreaDualCost actualDualSaturationMass
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add U V,←integral_add A B]
  exact integral_mono_ae (U.add V) (A.add B) (actual_weak_dual_blend_saturation_gain J K D G S S1 S2)

#print axioms actual_weak_dual_cost_saturation_gain
end AdS4CFT3.DiskQES.Angular
