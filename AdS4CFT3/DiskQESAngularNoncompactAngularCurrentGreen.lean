import AdS4CFT3.DiskQESAngularPrescribedMeanZeroNoncompactCurrent

/-!
# Actual angular-only Green identity with no radial support cutoff
The true angular primitive's derivative is εF and
its product with every actual physical periodic test
has a genuine angular FTC cancellation at each
interior t. Both weighted current/test work and
measured state/height work are true L¹ products
on the full physical disk. Actual Fubini and angular
periodicity therefore give the complete physical
Green identity without compact radial support.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_noncompact_angular_primitive_test_slice {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (P : CirclePeriodicGraph (compactChartGraph F)) (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (∫φ in (0:ℝ)..2*π,eps*F (t,φ)*g t φ+prescribedMeanZeroAngularCurrent F eps t φ*graphAngular g t φ)=0 := by
  have J:∀φ∈Icc (0:ℝ) (2*π),HasDerivAt (prescribedMeanZeroAngularCurrent F eps t) (eps*F (t,φ)) φ:=
    fun φ _=>actual_prescribed_angular_primitive_derivative C eps t φ
  have G0:∀φ∈Icc (0:ℝ) (2*π),HasDerivAt (g t) (graphAngular g t φ) φ:=
    fun φ _=>(G.jets.q0 t T φ).hasDerivAt
  have D:ContinuousOn (fun φ=>eps*F (t,φ)) (Icc (0:ℝ) (2*π)):=
    ((C.comp (continuous_const.prodMk continuous_id)).const_mul eps).continuousOn
  have E:ContinuousOn (graphAngular g t) (Icc (0:ℝ) (2*π)):=
    fun φ _=>(G.jets.qφ t T φ).continuousAt.continuousWithinAt
  have W:=compact_product_green_FTC (show (0:ℝ)≤2*π by positivity) J G0 D E
  have V:prescribedMeanZeroAngularCurrent F eps t (2*π)=prescribedMeanZeroAngularCurrent F eps t 0:=by
    simpa only [zero_add] using actual_prescribed_angular_primitive_periodic C P Z eps t 0
  have U:g t (2*π)=g t 0:=by simpa only [zero_add] using Q t 0
  rw [V,U,sub_self] at W
  exact W

theorem actual_noncompact_angular_test_work_integrable {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>prescribedMeanZeroAngularCurrent F eps x.1 x.2*measuredGraphA g x) diskMeasure := by
  have I:= (actual_prescribed_mean_zero_weighted_current_memLp C eps).integrable_mul (physical_weighted_A_memLp G)
  apply I.congr
  filter_upwards [ae_actual_depth] with x X
  have W:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  change (prescribedMeanZeroAngularCurrent F eps x.1 x.2/sqrt (angularWeight x.1))*(sqrt (angularWeight x.1)*measuredGraphA g x)=_
  field_simp [(sqrt_pos.mpr W).ne']

theorem actual_noncompact_angular_source_work_integrable {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>eps*F x*measuredGraphHeight g x) diskMeasure :=
  ((actual_prescribed_continuous_source_disk_memLp C).const_mul eps).integrable_mul (physical_graph_height_memLp G)

theorem actual_noncompact_angular_primitive_full_green {F : ℝ×ℝ→ℝ} (C : Continuous F)
    (P : CirclePeriodicGraph (compactChartGraph F)) (Z : ∀t:ℝ,(∫η in (0:ℝ)..2*π,F (t,η))=0)
    (eps : ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    (∫x,eps*F x*measuredGraphHeight g x ∂diskMeasure)+
      (∫x,prescribedMeanZeroAngularCurrent F eps x.1 x.2*measuredGraphA g x ∂diskMeasure)=0 := by
  have I:=actual_noncompact_angular_source_work_integrable C eps G
  have J:=actual_noncompact_angular_test_work_integrable C eps G
  rw [←integral_add I J]
  let f:=fun x:ℝ×ℝ=>eps*F x*measuredGraphHeight g x+prescribedMeanZeroAngularCurrent F eps x.1 x.2*measuredGraphA g x
  have IJ:Integrable f (RadialChartMeasure.prod fullCircleVolume):=I.add J
  change (∫x,f x ∂RadialChartMeasure.prod fullCircleVolume)=0
  rw [integral_prod _ IJ]
  have E:(fun t:ℝ=>∫φ:ℝ,f (t,φ) ∂fullCircleVolume)=ᵐ[RadialChartMeasure] fun _=>0:=by
    unfold RadialChartMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
    change (∫φ in Ioc (0:ℝ) (2*π),f (t,φ))=0
    rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact actual_noncompact_angular_primitive_test_slice C P Z eps G Q T
  rw [integral_congr_ae E,integral_zero]

#print axioms actual_noncompact_angular_primitive_full_green
end AdS4CFT3.DiskQES.Angular
