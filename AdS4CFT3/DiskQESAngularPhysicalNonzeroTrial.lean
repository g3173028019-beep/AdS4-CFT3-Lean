import AdS4CFT3.DiskQESAngularNegativeQuadraticNoGlobalMinimum
import AdS4CFT3.DiskQESAngularRadialResponseEnergyLipschitz

/-!
# The actual weak periodic space has a nonzero physical height direction
The genuine radial cubic trial h(t,φ)=t³ has exact
classical interior jets, finite measured physical
Jacobi energy and the required vacuum-rim cubic trace.
Its actual reconstructed height norm squared equals
2π/7, not zero. Hence the preceding negative-state
no-global-minimum result does not need an abstract
nontrivial-space assumption in the physical periodic
gradient completion used for the disk.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

def physicalCubicRadialTrial (t _φ : ℝ):ℝ := t^3

theorem physical_cubic_radial_trial_r (t φ : ℝ):graphRadial physicalCubicRadialTrial t φ=3*t^2 := by
  unfold graphRadial physicalCubicRadialTrial
  simpa using (hasDerivAt_pow 3 t).deriv

theorem physical_cubic_radial_trial_a (t φ : ℝ):graphAngular physicalCubicRadialTrial t φ=0 := by
  unfold graphAngular physicalCubicRadialTrial
  exact deriv_const _ _

theorem physical_cubic_radial_trial_jets : InteriorGraphJets physicalCubicRadialTrial := by
  constructor
  · intro t T φ
    unfold physicalCubicRadialTrial
    fun_prop
  · intro t T φ
    exact differentiableAt_const _
  · intro t T φ
    simp only [physical_cubic_radial_trial_r]
    fun_prop
  · intro t T φ
    simp only [physical_cubic_radial_trial_a]
    exact differentiableAt_const _
  · intro t T φ
    exact (differentiableAt_const (c:=3*t^2)).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>physical_cubic_radial_trial_r t x)
  · intro t T φ
    exact (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun x=>physical_cubic_radial_trial_a t x)

theorem physical_cubic_radial_trial_quad {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (measuredGraphR physicalCubicRadialTrial) (measuredGraphA physicalCubicRadialTrial) x=
      (9/2)*(1-x.1^2)*x.1^2 := by
  unfold fullQuad quadratic measuredGraphR measuredGraphA
  rw [physical_cubic_radial_trial_r,physical_cubic_radial_trial_a]
  unfold radialWeight ang
  field_simp [X.1.ne']
  ring

theorem physical_cubic_radial_trial_admissible : PhysicalFiniteGraph physicalCubicRadialTrial := by
  refine ⟨physical_cubic_radial_trial_jets,?_,?_,?_,?_,?_⟩
  · change Measurable (fun x:ℝ×ℝ=>x.1^3)
    fun_prop
  · have E:measuredGraphR physicalCubicRadialTrial=fun x:ℝ×ℝ=>3*x.1^2:=
      funext fun x=>physical_cubic_radial_trial_r x.1 x.2
    rw [E]
    exact (by fun_prop : Measurable (fun x:ℝ×ℝ=>3*x.1^2)).aemeasurable
  · have E:measuredGraphA physicalCubicRadialTrial=fun _:ℝ×ℝ=>0:=
      funext fun x=>physical_cubic_radial_trial_a x.1 x.2
    rw [E]
    exact aemeasurable_const
  · have I:IntervalIntegrable (fun t:ℝ=>(9/2)*(1-t^2)*t^2) volume 0 1:=
      (by fun_prop : Continuous (fun t:ℝ=>(9/2)*(1-t^2)*t^2)).continuousOn.intervalIntegrable
    have J:Integrable (fun t:ℝ=>(9/2)*(1-t^2)*t^2) RadialChartMeasure:=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
    have K:Integrable (fun x:ℝ×ℝ=>(9/2)*(1-x.1^2)*x.1^2) diskMeasure:=J.comp_fst fullCircleVolume
    apply K.congr
    filter_upwards [ae_actual_depth] with x X
    exact (physical_cubic_radial_trial_quad X).symm
  · refine ⟨1,by norm_num,?_⟩
    intro t T φ
    unfold physicalCubicRadialTrial
    rw [abs_of_nonneg (pow_nonneg T.1 _),one_mul]

theorem physical_cubic_radial_trial_height_integral :
    (∫x:ℝ×ℝ,(physicalCubicRadialTrial x.1 x.2)^2 ∂diskMeasure)=2*π/7 := by
  have I:IntervalIntegrable (fun t:ℝ=>t^6) volume 0 1:=(continuous_id.pow 6).continuousOn.intervalIntegrable
  have J:Integrable (fun t:ℝ=>t^6) RadialChartMeasure:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
  have K:Integrable (fun x:ℝ×ℝ=>x.1^6) (RadialChartMeasure.prod fullCircleVolume):=J.comp_fst fullCircleVolume
  unfold physicalCubicRadialTrial
  simp only [←pow_mul]
  change (∫x:ℝ×ℝ,x.1^6 ∂RadialChartMeasure.prod fullCircleVolume)=_
  rw [integral_prod _ K]
  have E:(fun t:ℝ=>∫φ:ℝ,(t,φ).1^6 ∂fullCircleVolume)=fun t=>2*π*t^6:=by
    funext t
    change (∫_:ℝ,t^6 ∂fullCircleVolume)=_
    rw [integral_const,smul_eq_mul,full_circle_real_mass]
  rw [E,integral_const_mul]
  change 2*π*(∫t in Ioo (0:ℝ) 1,t^6)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num
  ring

theorem physical_cubic_radial_trial_height_norm :
    ‖diskPhysicalHeightL2 physical_cubic_radial_trial_admissible‖^2=2*π/7 := by
  rw [←real_inner_self_eq_norm_sq]
  unfold diskPhysicalHeightL2
  rw [actual_L2_inner_real]
  change (∫x:ℝ×ℝ,physicalCubicRadialTrial x.1 x.2*physicalCubicRadialTrial x.1 x.2 ∂diskMeasure)=_
  simpa only [←pow_two] using physical_cubic_radial_trial_height_integral

theorem actual_periodic_physical_height_direction_nonzero {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    ∃v:periodicPhysicalClosure H P,periodicHeightOperator H P v≠0 := by
  let G:=physical_cubic_radial_trial_admissible
  have Q:CirclePeriodicGraph physicalCubicRadialTrial:=fun _ _=>rfl
  let v:periodicPhysicalClosure H P:=⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩
  refine ⟨v,?_⟩
  rw [periodic_height_operator_actual H P G Q]
  intro E
  have K:=physical_cubic_radial_trial_height_norm
  rw [E,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at K
  linarith only [K,pi_pos]

theorem actual_negative_quadratic_state_no_physical_global_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {l : ℝ} (L : l<0)
    (eps : ℝ):
    ¬∃m:ℝ,∀w:periodicPhysicalClosure H P,
      m≤actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l) w eps := by
  obtain ⟨v,V⟩:=actual_periodic_physical_height_direction_nonzero H P
  exact actual_negative_quadratic_state_entropy_not_bounded_below H P F L eps v V

#print axioms actual_periodic_physical_height_direction_nonzero
#print axioms actual_negative_quadratic_state_no_physical_global_minimum
end AdS4CFT3.DiskQES.Angular
