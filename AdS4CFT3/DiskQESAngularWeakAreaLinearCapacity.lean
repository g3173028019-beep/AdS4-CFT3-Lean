import AdS4CFT3.DiskQESAngularExactAreaForceCapacity

/-!
# Exact nonlinear physical area has linear growth along finite-capacity tests
The square-root full area defect on a scaled actual
gradient direction λv obeys
A[λv]≤|λ|∫sqrt(v_r²+v_φ²)/t.
This estimate does not require pointwise bounded slope
and is not a perturbative expansion. It gives the
correct geometric linear growth scale relevant to the
affine-state strong-force nonexistence obstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_area_sqrt_linear_bound {t : ℝ} (T : 0<t) (r a l : ℝ):
    damped 1 t (((l*r)^2+(l*a)^2)/2)≤|l| * (sqrt (r^2+a^2)/t) := by
  let q:=sqrt (r^2+a^2)
  have Q:0≤q:=sqrt_nonneg _
  have Q2:q^2=r^2+a^2:=sq_sqrt (by positivity)
  have H:sqrt (1+2*t^2*(((l*r)^2+(l*a)^2)/2))≤1+t*|l| *q:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    have E:(t*|l| *q)^2=t^2*(l^2)*(r^2+a^2):=by rw [mul_pow,mul_pow,sq_abs,Q2]
    nlinarith only [E,mul_nonneg (mul_nonneg T.le (abs_nonneg l)) Q]
  rw [physical_damped_one_rationalized T (by positivity)]
  apply (div_le_iff₀ (sq_pos_of_pos T)).mpr
  have E:|l| * (q/t)*t^2=t*|l| *q:=by field_simp [T.ne']
  rw [E]
  linarith only [H]

theorem actual_weak_area_linear_capacity (v : DiskEnergyHilbert) (l : ℝ)
    (I : Integrable (actualWeakTestCapacityDensity v) diskMeasure):
    weakPhysicalAreaDefect (l • v)≤|l| * actualWeakTestCapacity v := by
  unfold weakPhysicalAreaDefect actualWeakTestCapacity
  rw [←integral_const_mul]
  apply integral_mono_ae (weak_physical_area_integrable (l • v)) (I.const_mul |l|)
  filter_upwards [Lp.coeFn_smul l (v 0),Lp.coeFn_smul l (v 1),ae_actual_depth] with x R A X
  unfold weakPhysicalAreaDensity weakJacobiDensity actualWeakTestCapacityDensity
  change damped 1 x.1 ((((l • v 0:DiskGradientL2) x)^2+((l • v 1:DiskGradientL2) x)^2)/2)≤_
  rw [R,A,Pi.smul_apply,Pi.smul_apply]
  exact actual_area_sqrt_linear_bound X.1 _ _ _

#print axioms actual_weak_area_linear_capacity
end AdS4CFT3.DiskQES.Angular
