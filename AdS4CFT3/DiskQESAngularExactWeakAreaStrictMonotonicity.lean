import AdS4CFT3.DiskQESAngularExactAreaPairMonotonicity
import AdS4CFT3.DiskQESAngularExactWeakAreaForceVector

/-!
# Strict monotonicity of the actual complete weak area force
The exact area force is strictly monotone in the genuine
complete measured energy space. Its difference pairing
is the integral of the actual pointwise nonnegative
two-component monotonicity work; a zero integral forces
the two measured weighted gradients to agree a.e. This
does not assert uniform coercivity for arbitrarily large
gradients or general QES existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem exact_weak_area_directional_density_integrable (u v : DiskEnergyHilbert):
    Integrable (actualWeakAreaDirectionalDensity u v) diskMeasure := by
  have R:Integrable (fun x=>exactWeakAreaDamping u x*u 0 x*v 0 x) diskMeasure:=
    (exact_weak_area_component_memLp u 0).integrable_mul (Lp.memLp (v 0))
  have A:Integrable (fun x=>exactWeakAreaDamping u x*u 1 x*v 1 x) diskMeasure:=
    (exact_weak_area_component_memLp u 1).integrable_mul (Lp.memLp (v 1))
  apply (R.add A).congr
  exact ae_of_all _ fun x=>by
    unfold actualWeakAreaDirectionalDensity actualAreaLineForce exactWeakAreaDamping
    simp only [Pi.add_apply,zero_mul,add_zero]
    ring

def exactWeakAreaMonotoneWork (u v : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ :=
  physicalPairAreaMonotoneWork x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x)

theorem exact_weak_area_monotone_work_actual (u v : DiskEnergyHilbert):
    (fun x=>actualWeakAreaDirectionalDensity u (u-v) x-actualWeakAreaDirectionalDensity v (u-v) x)=ᵐ[diskMeasure]
      exactWeakAreaMonotoneWork u v := by
  filter_upwards [Lp.coeFn_sub (u 0) (v 0),Lp.coeFn_sub (u 1) (v 1)] with x R A
  unfold actualWeakAreaDirectionalDensity actualAreaLineForce exactWeakAreaMonotoneWork physicalPairAreaMonotoneWork physicalPairAreaRoot
  simp only [zero_mul,add_zero]
  change (u 0 x*((u 0-v 0:DiskGradientL2) x)+u 1 x*((u 1-v 1:DiskGradientL2) x))/
    sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2))-
    (v 0 x*((u 0-v 0:DiskGradientL2) x)+v 1 x*((u 1-v 1:DiskGradientL2) x))/
    sqrt (1+x.1^2*((v 0 x)^2+(v 1 x)^2))=_
  rw [R,A,Pi.sub_apply,Pi.sub_apply]
  ring

theorem exact_weak_area_monotone_work_integrable (u v : DiskEnergyHilbert):
    Integrable (exactWeakAreaMonotoneWork u v) diskMeasure :=
  ((exact_weak_area_directional_density_integrable u (u-v)).sub
    (exact_weak_area_directional_density_integrable v (u-v))).congr (exact_weak_area_monotone_work_actual u v)

theorem exact_weak_area_force_difference_pair (u v : DiskEnergyHilbert):
    inner ℝ (exactWeakAreaForceVector u-exactWeakAreaForceVector v) (u-v)=
      ∫x,exactWeakAreaMonotoneWork u v x ∂diskMeasure := by
  rw [inner_sub_left,exact_weak_area_force_pair,exact_weak_area_force_pair]
  unfold actualWeakAreaDirectionalVariation
  rw [←integral_sub (exact_weak_area_directional_density_integrable u (u-v))
    (exact_weak_area_directional_density_integrable v (u-v))]
  exact integral_congr_ae (exact_weak_area_monotone_work_actual u v)

theorem exact_weak_area_force_monotone (u v : DiskEnergyHilbert):
    0≤ inner ℝ (exactWeakAreaForceVector u-exactWeakAreaForceVector v) (u-v) := by
  rw [exact_weak_area_force_difference_pair]
  exact integral_nonneg fun x=>exact_pair_area_monotonicity x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x)

theorem exact_weak_area_force_pair_zero_iff (u v : DiskEnergyHilbert):
    inner ℝ (exactWeakAreaForceVector u-exactWeakAreaForceVector v) (u-v)=0↔u=v := by
  constructor
  · intro E
    rw [exact_weak_area_force_difference_pair] at E
    have N:0≤ᵐ[diskMeasure] exactWeakAreaMonotoneWork u v:=ae_of_all _ fun x=>
      exact_pair_area_monotonicity x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x)
    have Z:exactWeakAreaMonotoneWork u v=ᵐ[diskMeasure] 0:=
      (integral_eq_zero_iff_of_nonneg_ae N (exact_weak_area_monotone_work_integrable u v)).mp E
    have C:∀ᵐx ∂diskMeasure,u 0 x=v 0 x∧u 1 x=v 1 x:=by
      filter_upwards [Z] with x H
      exact (exact_pair_area_monotone_zero_iff x.1 (u 0 x) (u 1 x) (v 0 x) (v 1 x)).mp H
    apply PiLp.ext
    intro i
    fin_cases i
    · exact Lp.ext (C.mono fun x X=>X.1)
    · exact Lp.ext (C.mono fun x X=>X.2)
  · intro E
    subst v
    rw [sub_self,sub_self,inner_zero_left]

theorem exact_weak_area_force_strict_monotone (u v : DiskEnergyHilbert) (E : u≠v):
    0< inner ℝ (exactWeakAreaForceVector u-exactWeakAreaForceVector v) (u-v) :=
  lt_of_le_of_ne (exact_weak_area_force_monotone u v) (fun Z=>E ((exact_weak_area_force_pair_zero_iff u v).mp Z.symm))

theorem exact_periodic_area_force_strict_monotone {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (u v : periodicPhysicalClosure H P) (E : u≠v):
    0< inner ℝ (exactPeriodicAreaForce H P u-exactPeriodicAreaForce H P v) (u-v) := by
  rw [inner_sub_left,actual_exact_periodic_area_force_pair,actual_exact_periodic_area_force_pair]
  change 0<actualWeakAreaDirectionalVariation u.1 (u.1-v.1)-actualWeakAreaDirectionalVariation v.1 (u.1-v.1)
  rw [←exact_weak_area_force_pair,←exact_weak_area_force_pair,←inner_sub_left]
  exact exact_weak_area_force_strict_monotone _ _ (fun Z=>E (Subtype.ext Z))

#print axioms exact_weak_area_force_strict_monotone
#print axioms exact_periodic_area_force_strict_monotone
end AdS4CFT3.DiskQES.Angular
