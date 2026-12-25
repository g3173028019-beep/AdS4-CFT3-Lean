import AdS4CFT3.DiskQESAngularCriticalConstantRadialNoPrimal
import AdS4CFT3.DiskQESAngularDualInverseFiniteAreaL1

/-!
# Critical radial inverse has infinite physical area, not just infinite H¹ energy

The exact constant-source critical inverse weighted
gradient has a genuine |t−a|⁻¹ pole. The pole fails L¹
on the physical measure, so the critical optimizer
cannot have finite inverse area either. The original
weak affine entropy infimum is finite nonetheless:
its sequence of actual approximating fields can
have unbounded area canceled by state work. This
distinction is crucial when ruling out any strictly
subcritical dual comparison at the critical state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_critical_radial_inverse_abs_pole {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1) {t : ℝ}
    (T : t∈Ioo constantRadialPeakDepth (constantRadialPeakDepth+criticalRadialPoleWidth)):
    sqrt (constantRadialPeakCapacity/20)/(t-constantRadialPeakDepth)≤
      |actualRadialInverseWeighted eps (fun _=>M) t| := by
  have C:0<constantRadialPeakCapacity/20:=div_pos constant_radial_peak_capacity_pos (by norm_num)
  have T0:0<t-constantRadialPeakDepth:=sub_pos.mpr T.1
  apply (sq_le_sq₀ (div_nonneg (sqrt_nonneg _) T0.le) (abs_nonneg _)).mp
  rw [div_pow,sq_sqrt C.le,sq_abs]
  exact actual_critical_radial_inverse_weighted_pole A T

theorem actual_critical_radial_inverse_not_L1 {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    ¬Integrable (actualDualInverseComponent (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps) 0) diskMeasure := by
  intro I
  let a:=constantRadialPeakDepth
  let c:=sqrt (constantRadialPeakCapacity/20)
  let w:=criticalRadialPoleWidth
  have C:0<c:=sqrt_pos.mpr (div_pos constant_radial_peak_capacity_pos (by norm_num))
  have W:0<w:=critical_radial_pole_width_pos
  have L:Integrable (fun x=>actualRadialInverseWeighted eps (fun _=>M) x.1) diskMeasure:=
    I.congr (general_radial_inverse_weighted_representative (prescribed_constant_radial_source M) eps)
  have Z:fullCircleVolume≠0:=by
    intro H
    have M0:=full_circle_real_mass
    rw [H] at M0
    simp [Measure.real] at M0
  have L0:IntegrableOn (actualRadialInverseWeighted eps (fun _=>M)) (Ioo (0:ℝ) 1) volume:=
    (Integrable.comp_fst_iff Z).mp L
  have L1:IntegrableOn (fun t=>|actualRadialInverseWeighted eps (fun _=>M) t|) (Ioo (0:ℝ) 1) volume:=L0.abs
  have J:IntegrableOn (fun t=>|actualRadialInverseWeighted eps (fun _=>M) t|) (Ioo a (a+w)) volume:=
    L1.mono_set (fun t T=>critical_radial_pole_strip T)
  have H:IntegrableOn (fun t=>c/(t-a)) (Ioo a (a+w)) volume:=by
    apply J.mono'
    · exact (show Measurable (fun t:ℝ=>c/(t-a)) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
      rw [Real.norm_of_nonneg (div_nonneg C.le (sub_nonneg.mpr T.1.le))]
      exact actual_critical_radial_inverse_abs_pole A T
  have HI:IntervalIntegrable (fun t=>c/(t-a)) volume a (a+w):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith only [W])).mpr H
  have K:=HI.comp_add_right a
  have KI:IntervalIntegrable (fun x:ℝ=>c/x) volume 0 w:=by
    simpa only [add_sub_cancel_right,add_sub_cancel_left,sub_self] using K
  have KU:IntervalIntegrable (fun x:ℝ=>c⁻¹*(c/x)) volume 0 w:=KI.const_mul _
  have U:IntervalIntegrable (fun x:ℝ=>x⁻¹) volume 0 w:=by
    have Q:(fun x:ℝ=>c⁻¹*(c/x))=(fun x:ℝ=>x⁻¹):=by
      funext x
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ C.ne',one_mul]
    rwa [Q] at KU
  have V:IntegrableOn (fun x:ℝ=>x⁻¹) (Ioo (0:ℝ) w) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le W.le).mp U
  have V0:IntegrableOn (fun x:ℝ=>x^(-1:ℝ)) (Ioo (0:ℝ) w) volume:=by
    apply V.congr_fun _ measurableSet_Ioo
    intro x X
    change x⁻¹=x^(-1:ℝ)
    rw [rpow_neg X.1.le,rpow_one]
  have Impossible:= (intervalIntegral.integrableOn_Ioo_rpow_iff W).mp V0
  norm_num at Impossible

theorem actual_critical_radial_inverse_area_nonintegrable {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    ¬Integrable (actualDualInverseAreaDensity (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps)) diskMeasure := by
  intro I
  exact actual_critical_radial_inverse_not_L1 A (actual_dual_inverse_component_L1_of_finite_area I 0)

#print axioms actual_critical_radial_inverse_not_L1
#print axioms actual_critical_radial_inverse_area_nonintegrable
end AdS4CFT3.DiskQES.Angular
