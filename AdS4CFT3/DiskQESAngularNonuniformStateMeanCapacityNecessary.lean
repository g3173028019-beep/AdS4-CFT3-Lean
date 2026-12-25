import AdS4CFT3.DiskQESAngularContinuousRadialCapacityThreshold
import AdS4CFT3.DiskQESAngularPrescribedNoncompactMeanModel

/-!
# Necessary radial capacity for arbitrary nonuniform independent affine sources

Every given continuous nonuniform physical state force
has a genuine circular average. Its true work on any
radial physical probe is exactly the work of that
radial mean, by actual product-measure integration.
Thus the preceding local radial capacity obstruction
applies even when the independent state and all
possible optimizing shapes or currents have arbitrary
angular dependence. A supercritical radial mean
alone forces the original nonuniform entropy to be
unbounded below. Small or subcritical mean does not,
by itself, assert nonuniform primal existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def prescribedCircularMeanRadialSource {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M):
    PrescribedRadialAffineSource (prescribedCircularMean F) :=
  ⟨actual_prescribed_noncompact_radial_mean_memLp C M0 U,
    (actual_prescribed_circular_mean_continuous C).measurable,
    fun _ _=>(actual_prescribed_circular_mean_continuous C).continuousAt⟩

theorem actual_nonuniform_state_radial_probe_work_match {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    (q : ℝ→ℝ) (V : PhysicalFiniteGraph (radialCompactDerivativeGraph q)):
    let v:periodicPhysicalClosure H P:=⟨diskEnergyVector V,periodic_gradient_mem H P V (radial_compact_derivative_graph_periodic q)⟩
    inner ℝ (actualPrescribedContinuousStateForce C) (periodicHeightOperator H P v)=
      inner ℝ (generalRadialDiskForce (prescribedCircularMeanRadialSource C M0 U)) (periodicHeightOperator H P v) := by
  let S:=prescribedCircularMeanRadialSource C M0 U
  let R:=radial_reference_small_state S
  let f:=fun x:ℝ×ℝ=>F x*measuredGraphHeight (radialCompactDerivativeGraph q) x
  let g:=fun x:ℝ×ℝ=>prescribedCircularMean F x.1*measuredGraphHeight (radialCompactDerivativeGraph q) x
  have I:Integrable f diskMeasure:=(actual_prescribed_continuous_source_disk_memLp C).integrable_mul (physical_graph_height_memLp V)
  have J:Integrable g diskMeasure:=(radial_affine_disk_source_memLp R).integrable_mul (physical_graph_height_memLp V)
  dsimp only
  rw [periodic_height_operator_actual H P V (radial_compact_derivative_graph_periodic q)]
  unfold actualPrescribedContinuousStateForce generalRadialDiskForce radialAffineDiskForce diskPhysicalHeightL2
  rw [actual_L2_inner_real,actual_L2_inner_real]
  change (∫x,f x ∂diskMeasure)=∫x,g x ∂diskMeasure
  unfold diskMeasure at I J ⊢
  rw [integral_prod _ I,integral_prod _ J]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  let z:ℝ:=∫x in 0..t,q x
  change (∫φ in Ioc (0:ℝ) (2*π),F (t,φ)*z)=∫φ in Ioc (0:ℝ) (2*π),prescribedCircularMean F t*z
  rw [integral_mul_const,integral_const]
  have W:(volume.restrict (Ioc (0:ℝ) (2*π))).real univ=2*π:=full_circle_real_mass
  rw [W,smul_eq_mul]
  unfold prescribedCircularMean
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  field_simp [Real.pi_ne_zero]

theorem actual_nonuniform_state_supercritical_mean_no_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M) (eps : ℝ)
    (Z : 1<radialStatePeakSaturation eps (prescribedCircularMean F)):
    ¬∃k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C) eps k := by
  let S:=prescribedCircularMeanRadialSource C M0 U
  obtain ⟨a,A,_,B⟩:=positive_radial_peak_interior S eps (zero_lt_one.trans Z)
  exact actual_radial_pointwise_supercritical_no_dual_of_radial_work_match H P S
    (actualPrescribedContinuousStateForce C) (actual_nonuniform_state_radial_probe_work_match H P C M0 U)
    eps A (B ▸ Z)

theorem actual_nonuniform_state_finite_entropy_requires_mean_capacity {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {eps : ℝ} (E : 0<eps)
    (B : BddBelow (range (fun v:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy (actualPrescribedContinuousStateForce C)) v eps))):
    radialStatePeakSaturation eps (prescribedCircularMean F)≤1 := by
  by_contra! Z
  exact actual_nonuniform_state_supercritical_mean_no_dual H P C M0 U eps Z
    ((actual_affine_generalized_entropy_bddBelow_iff_feasible_dual H P _ E).mp B)

theorem actual_nonuniform_state_supercritical_mean_unbounded_entropy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    {F : ℝ×ℝ→ℝ} (C : Continuous F) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {eps : ℝ} (E : 0<eps) (Z : 1<radialStatePeakSaturation eps (prescribedCircularMean F)):
    ∀m:ℝ,∃v:periodicPhysicalClosure H P,actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (actualPrescribedContinuousStateForce C)) v eps<m :=
  actual_affine_no_dual_primal_unbounded_below H P _ E
    (actual_nonuniform_state_supercritical_mean_no_dual H P C M0 U eps Z)

#print axioms actual_nonuniform_state_finite_entropy_requires_mean_capacity
#print axioms actual_nonuniform_state_supercritical_mean_unbounded_entropy
end AdS4CFT3.DiskQES.Angular
