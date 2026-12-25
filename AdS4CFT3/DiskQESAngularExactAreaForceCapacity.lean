import AdS4CFT3.DiskQESAngularExactWeakQESStationarity
import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity

/-!
# Universal necessary physical state-force capacity from nonlinear area saturation
The exact nonlinear area current has bounded pointwise
scaled norm, strictly below one at each positive depth.
Therefore work against any actual periodic weak test
is bounded by its weighted total-variation capacity
∫ sqrt(v_r²+v_φ²)/t whenever this is integrable. This is
a genuine restriction on the state force of every
exact QES, independent of any bounded slope assumption
or source representation. Excessive affine state work
cannot be canceled by the physical area current.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem exact_area_force_capacity_pointwise {t : ℝ} (T : 0<t) (r a v w : ℝ):
    |actualAreaLineForce t r a v w 0|≤sqrt (v^2+w^2)/t := by
  let z:=sqrt (1+t^2*(r^2+a^2))
  let q:=sqrt (v^2+w^2)
  have Z:0<z:=sqrt_pos.mpr (by positivity)
  have Q:0≤q:=sqrt_nonneg _
  have E:z^2=1+t^2*(r^2+a^2):=sq_sqrt (by positivity)
  have F:q^2=v^2+w^2:=sq_sqrt (by positivity)
  have H:(r*v+a*w)^2≤(r^2+a^2)*(v^2+w^2):=by
    nlinarith only [sq_nonneg (r*w-a*v)]
  have A:|r*v+a*w| *t≤z*q:=by
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) T.le) (mul_nonneg Z.le Q)).mp
    rw [mul_pow,sq_abs,mul_pow,E,F]
    nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg t),sq_nonneg v,sq_nonneg w]
  unfold actualAreaLineForce
  simp only [zero_mul,add_zero]
  change |(r*v+a*w)/z|≤q/t
  rw [abs_div,abs_of_pos Z]
  exact (div_le_div_iff₀ Z T).mpr (by simpa only [mul_comm z q] using A)

def actualWeakTestCapacityDensity (v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ:=
  sqrt ((v 0 x)^2+(v 1 x)^2)/x.1

def actualWeakTestCapacity (v : DiskEnergyHilbert):ℝ:=
  ∫x,actualWeakTestCapacityDensity v x ∂diskMeasure

theorem actual_weak_area_work_capacity_bound (u v : DiskEnergyHilbert)
    (I : Integrable (actualWeakTestCapacityDensity v) diskMeasure):
    |actualWeakAreaDirectionalVariation u v|≤actualWeakTestCapacity v := by
  unfold actualWeakAreaDirectionalVariation actualWeakTestCapacity
  have D:=exact_weak_area_directional_density_integrable u v
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono_ae D.abs I
  filter_upwards [ae_actual_depth] with x X
  exact exact_area_force_capacity_pointwise X.1 _ _ _ _

theorem actual_exact_qes_state_work_capacity {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (u v : periodicPhysicalClosure H P)
    (F : DiskGradientL2) {eps : ℝ} (E : eps≠0)
    (Q : exactPeriodicQESResidual H P u F eps=0)
    (I : Integrable (actualWeakTestCapacityDensity v.1) diskMeasure):
    |eps*inner ℝ F (periodicHeightOperator H P v)|≤actualWeakTestCapacity v.1 := by
  have R:inner ℝ (exactPeriodicQESResidual H P u F eps) v=0:=by rw [Q,inner_zero_left]
  unfold exactPeriodicQESResidual at R
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,actual_exact_periodic_area_force_pair,periodic_height_force_pair] at R
  have S:eps*inner ℝ F (periodicHeightOperator H P v)= -actualWeakAreaDirectionalVariation u.1 v.1:=by
    have R0:inner ℝ F (periodicHeightOperator H P v)= -(eps⁻¹*actualWeakAreaDirectionalVariation u.1 v.1):=by linarith only [R]
    rw [R0]
    field_simp [E]
  rw [S,abs_neg]
  exact actual_weak_area_work_capacity_bound u.1 v.1 I

theorem actual_exact_qes_no_solution_of_excess_state_work {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : eps≠0)
    (v : periodicPhysicalClosure H P) (I : Integrable (actualWeakTestCapacityDensity v.1) diskMeasure)
    (A : actualWeakTestCapacity v.1< |eps*inner ℝ F (periodicHeightOperator H P v)|):
    ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0 := by
  rintro ⟨u,Q⟩
  exact (not_lt_of_ge (actual_exact_qes_state_work_capacity H P u v F E Q I)) A

#print axioms actual_exact_qes_state_work_capacity
#print axioms actual_exact_qes_no_solution_of_excess_state_work
end AdS4CFT3.DiskQES.Angular
