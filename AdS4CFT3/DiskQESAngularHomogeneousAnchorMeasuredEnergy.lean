import AdS4CFT3.DiskQESAngularHomogeneousBoundaryAnchorEnergy
import AdS4CFT3.DiskQESAngularInfinitePhysicalCubicCurrent

/-!
# Genuine L² probe estimates for the homogeneous boundary-source mode
The regular homogeneous U_q is not a normalizable test at
the conformal boundary, but its radial slope has bounded
true weighted energy on the whole chart. Its angular
height and the inverse-radial-weighted height are L² on
the physical axis strip. These are actual measured facts
used in the source-work Green readout and to exclude a
nonzero Wronskian at the degenerate axis.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem positive_anchor_radial_memLp (q : ℕ) (Q : 0<q):
    MemLp (fun t=>sqrt (radialWeight t)*deriv (U (q:ℝ)) t) 2
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have V:=positive_anchor_physical_C2 q
  have C:ContinuousOn (fun t=>sqrt (radialWeight t)*deriv (U (q:ℝ)) t) (Ioo (0:ℝ) 1):=by
    intro t T
    exact (((jacobi_radial_weight_d T).continuousAt.sqrt).mul
      ((V.jets t T).2.continuousAt)).continuousWithinAt
  rw [memLp_two_iff_integrable_sq (C.aestronglyMeasurable measurableSet_Ioo)]
  apply (integrable_const ((q:ℝ)^2*((q:ℝ)+1)^2)).mono'
    ((C.pow 2).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t T
  have P:0≤radialWeight t:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
  change ‖(sqrt (radialWeight t)*deriv (U (q:ℝ)) t)^2‖≤(q:ℝ)^2*((q:ℝ)+1)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt P]
  exact positive_anchor_radial_energy_bound Q T

theorem positive_anchor_angular_axis_memLp (q : ℕ) (Q : 0<q):
    MemLp (fun t=>sqrt (angularWeight t)*U (q:ℝ) t) 2
      (volume.restrict (Ioo (1/2:ℝ) 1)) := by
  let μ:=volume.restrict (Ioo (1/2:ℝ) 1)
  letI : IsFiniteMeasure μ:=by unfold μ;infer_instance
  have V:=positive_anchor_physical_C2 q
  have C:ContinuousOn (fun t=>sqrt (angularWeight t)*U (q:ℝ) t) (Ioo (1/2:ℝ) 1):=by
    intro t T
    have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
    exact (((jacobi_angular_weight_d T0).continuousAt.sqrt).mul
      ((V.jets t T0).1.continuousAt)).continuousWithinAt
  rw [memLp_two_iff_integrable_sq (C.aestronglyMeasurable measurableSet_Ioo)]
  apply (integrable_const (4*(1+(q:ℝ))^2)).mono'
    ((C.pow 2).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (1/2:ℝ) 1) measurableSet_Ioo] with t T
  have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T0.1) (ang_pos T0))).le
  change ‖(sqrt (angularWeight t)*U (q:ℝ) t)^2‖≤4*(1+(q:ℝ))^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,sq_sqrt W]
  exact positive_anchor_angular_axis_energy_bound Q T0 T.1.le

theorem physical_inverse_radial_weight_le_angular {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (radialWeight t)⁻¹≤angularWeight t := by
  have P:0<t^2:=sq_pos_of_pos T.1
  have W:0<ang t:=ang_pos T
  unfold radialWeight angularWeight
  rw [inv_div]
  apply (div_le_div_iff₀ W (mul_pos P W)).mpr
  have E:t^4≤1:=pow_le_one₀ T.1.le T.2.le
  have L:=mul_le_mul_of_nonneg_right E W.le
  nlinarith only [L]

theorem positive_anchor_inverse_radial_axis_memLp (q : ℕ) (Q : 0<q):
    MemLp (fun t=>U (q:ℝ) t/sqrt (radialWeight t)) 2
      (volume.restrict (Ioo (1/2:ℝ) 1)) := by
  let μ:=volume.restrict (Ioo (1/2:ℝ) 1)
  have V:=positive_anchor_physical_C2 q
  have C:ContinuousOn (fun t=>U (q:ℝ) t/sqrt (radialWeight t)) (Ioo (1/2:ℝ) 1):=by
    intro t T
    have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
    have P:0<radialWeight t:=div_pos (ang_pos T0) (sq_pos_of_pos T0.1)
    exact ((V.jets t T0).1.continuousAt.div (jacobi_radial_weight_d T0).continuousAt.sqrt
      (sqrt_pos.mpr P).ne').continuousWithinAt
  rw [memLp_two_iff_integrable_sq (C.aestronglyMeasurable measurableSet_Ioo)]
  apply (positive_anchor_angular_axis_memLp q Q).integrable_sq.mono'
    ((C.pow 2).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (1/2:ℝ) 1) measurableSet_Ioo] with t T
  have T0:t∈Ioo (0:ℝ) 1:=⟨(by norm_num : (0:ℝ)<1/2).trans T.1,T.2⟩
  have P:0≤radialWeight t:=(div_pos (ang_pos T0) (sq_pos_of_pos T0.1)).le
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T0.1) (ang_pos T0))).le
  change ‖(U (q:ℝ) t/sqrt (radialWeight t))^2‖≤(sqrt (angularWeight t)*U (q:ℝ) t)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),div_pow,sq_sqrt P,mul_pow,sq_sqrt W]
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (physical_inverse_radial_weight_le_angular T0) (sq_nonneg _)

#print axioms positive_anchor_radial_memLp
#print axioms positive_anchor_inverse_radial_axis_memLp
end AdS4CFT3.DiskQES.Angular
