import AdS4CFT3.DiskQESAngularRegularizedPhysicalPrimalEnergy

/-!
# Genuine lower bound for the regularized full primal for every measured state
Even if the unregularized affine generalized entropy
has no lower bound, its positive actual quadratic
regularization is bounded below by
−(|ε|‖F‖)²/(2λ). The area density is nonnegative
and the actual physical height reconstruction is
contractive in weighted gradient norm. Completing
the square gives the bound without assuming
coercivity of the unregularized area.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_area_defect_nonneg (u : DiskEnergyHilbert):0≤weakPhysicalAreaDefect u := by
  unfold weakPhysicalAreaDefect
  apply integral_nonneg
  intro x
  exact (damping_bounds (weak_jacobi_density_nonneg u x) 1 x.1).1

theorem actual_physical_affine_work_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (u : periodicPhysicalClosure H P):
    |eps*inner ℝ F (periodicHeightOperator H P u)|≤(|eps| * ‖F‖)*‖u‖ := by
  rw [abs_mul]
  calc
    _≤|eps| * (‖F‖*‖periodicHeightOperator H P u‖):=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    _≤|eps| * (‖F‖*‖u‖):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P u)
        (norm_nonneg _)) (abs_nonneg _)
    _=_:=by ring

theorem actual_regularized_physical_primal_lower_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l) (u : periodicPhysicalClosure H P):
    -(|eps| * ‖F‖)^2/(2*l)≤regularizedPhysicalAffinePrimal H P F eps l u := by
  let C:=|eps| * ‖F‖
  have A:=actual_weak_area_defect_nonneg u.1
  have B:=actual_physical_affine_work_bound H P F eps u
  have D:-C*‖u‖≤eps*inner ℝ F (periodicHeightOperator H P u):=by
    have E:=neg_abs_le (eps*inner ℝ F (periodicHeightOperator H P u))
    unfold C
    linarith only [B,E]
  have Q:-C^2/(2*l)≤ -C*‖u‖+l*‖u‖^2/2:=by
    apply (div_le_iff₀ (mul_pos (by norm_num) L)).mpr
    nlinarith only [sq_nonneg (l*‖u‖-C)]
  unfold regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy
  exact Q.trans (by linarith only [A,D])

theorem actual_regularized_physical_primal_range_bddBelow {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) {l : ℝ} (L : 0<l):
    BddBelow (range (regularizedPhysicalAffinePrimal H P F eps l)):=by
  refine ⟨-(|eps| * ‖F‖)^2/(2*l),?_⟩
  rintro _ ⟨u,rfl⟩
  exact actual_regularized_physical_primal_lower_bound H P F eps L u

#print axioms actual_regularized_physical_primal_lower_bound
end AdS4CFT3.DiskQES.Angular
