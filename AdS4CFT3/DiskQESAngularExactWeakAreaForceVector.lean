import AdS4CFT3.DiskQESAngularExactWeakAreaFirstVariation
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightOperator

/-!
# Exact nonlinear physical area gradient in the actual weak energy Hilbert space
The genuine first-variation density gives the physical
damping multiplier 1/sqrt(1+t²|D_w h|²), bounded between
zero and one. It therefore multiplies each actual measured
L² weighted component into an actual L² force vector.
Pairing gives the exact derived first variation, and its
orthogonal projection onto the true complete periodic
physical test space yields the exact weak area force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def exactWeakAreaDamping (u : DiskEnergyHilbert) (x : ℝ×ℝ):ℝ :=
  (sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2)))⁻¹

theorem exact_weak_area_damping_bound (u : DiskEnergyHilbert) (x : ℝ×ℝ):
    0≤exactWeakAreaDamping u x ∧ exactWeakAreaDamping u x≤1 := by
  have N:0≤x.1^2*((u 0 x)^2+(u 1 x)^2):=by positivity
  have P:1≤sqrt (1+x.1^2*((u 0 x)^2+(u 1 x)^2)):=by
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right N)
  unfold exactWeakAreaDamping
  exact ⟨inv_nonneg.mpr (sqrt_nonneg _),inv_le_one_of_one_le₀ P⟩

theorem exact_weak_area_damping_measurable (u : DiskEnergyHilbert):
    AEMeasurable (exactWeakAreaDamping u) diskMeasure := by
  have R: AEMeasurable (fun x=>u 0 x) diskMeasure:=(Lp.memLp (u 0)).aestronglyMeasurable.aemeasurable
  have A: AEMeasurable (fun x=>u 1 x) diskMeasure:=(Lp.memLp (u 1)).aestronglyMeasurable.aemeasurable
  have P:AEMeasurable (fun x:ℝ×ℝ=>1+x.1^2*((u 0 x)^2+(u 1 x)^2)) diskMeasure:=
    aemeasurable_const.add ((measurable_fst.aemeasurable.pow_const (2:ℕ)).mul
      ((R.pow_const (2:ℕ)).add (A.pow_const (2:ℕ))))
  exact (continuous_sqrt.measurable.comp_aemeasurable P).inv

theorem exact_weak_area_component_memLp (u : DiskEnergyHilbert) (i : Fin 2):
    MemLp (fun x=>exactWeakAreaDamping u x*u i x) 2 diskMeasure := by
  apply (Lp.memLp (u i)).norm.mono'
    (((exact_weak_area_damping_measurable u).mul (Lp.memLp (u i)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
  exact ae_of_all _ fun x=>by
    change ‖exactWeakAreaDamping u x*u i x‖≤‖u i x‖
    rw [norm_mul,Real.norm_eq_abs (exactWeakAreaDamping u x),abs_of_nonneg (exact_weak_area_damping_bound u x).1]
    exact (mul_le_mul_of_nonneg_right (exact_weak_area_damping_bound u x).2 (norm_nonneg _)).trans_eq (one_mul _)

def exactWeakAreaForceVector (u : DiskEnergyHilbert):DiskEnergyHilbert :=
  WithLp.toLp 2 ![(exact_weak_area_component_memLp u 0).toLp _,(exact_weak_area_component_memLp u 1).toLp _]

theorem exact_weak_area_force_pair (u v : DiskEnergyHilbert):
    inner ℝ (exactWeakAreaForceVector u) v=actualWeakAreaDirectionalVariation u v := by
  unfold exactWeakAreaForceVector actualWeakAreaDirectionalVariation
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  change inner ℝ ((exact_weak_area_component_memLp u 0).toLp _) (v 0)+
    inner ℝ ((exact_weak_area_component_memLp u 1).toLp _) (v 1)=_
  have A:=actual_L2_inner_real (exact_weak_area_component_memLp u 0) (Lp.memLp (v 0))
  have B:=actual_L2_inner_real (exact_weak_area_component_memLp u 1) (Lp.memLp (v 1))
  rw [Lp.toLp_coeFn] at A B
  rw [A,B]
  have RI:Integrable (fun x=>exactWeakAreaDamping u x*u 0 x*v 0 x) diskMeasure:=
    (exact_weak_area_component_memLp u 0).integrable_mul (Lp.memLp (v 0))
  have AI:Integrable (fun x=>exactWeakAreaDamping u x*u 1 x*v 1 x) diskMeasure:=
    (exact_weak_area_component_memLp u 1).integrable_mul (Lp.memLp (v 1))
  rw [←integral_add RI AI]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    unfold actualWeakAreaDirectionalDensity actualAreaLineForce exactWeakAreaDamping
    simp only [zero_mul,add_zero]
    ring

def exactPeriodicAreaForce {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P):periodicPhysicalClosure H P :=
  ⟨(periodicPhysicalClosure H P).starProjection (exactWeakAreaForceVector u.1),
    (periodicPhysicalClosure H P).starProjection_apply_mem _⟩

theorem actual_exact_periodic_area_force_pair {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (u v : periodicPhysicalClosure H P):
    inner ℝ (exactPeriodicAreaForce H P u) v=actualWeakAreaDirectionalVariation u.1 v.1 := by
  unfold exactPeriodicAreaForce
  change inner ℝ ((periodicPhysicalClosure H P).starProjection (exactWeakAreaForceVector u.1)) v.1=_
  rw [(periodicPhysicalClosure H P).inner_starProjection_left_eq_right,
    (periodicPhysicalClosure H P).starProjection_eq_self_iff.mpr v.2]
  exact exact_weak_area_force_pair u.1 v.1

#print axioms actual_exact_periodic_area_force_pair
end AdS4CFT3.DiskQES.Angular
