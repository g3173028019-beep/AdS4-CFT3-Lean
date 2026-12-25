import AdS4CFT3.DiskQESAngularRegularizedAffineLineFirstLaw
import AdS4CFT3.DiskQESAngularPrimalAttainmentStrongRegularizationLimit

/-!
# Vanishing regularization limit of the measured state first law

If the original physical affine QES is attained at
the given base force, its actual minimizing gradient
is the strong limit of the regularized solutions.
Thus the exact derivatives of the genuinely regularized
on-shell entropy along every measured force direction
converge to the original solution's height work.
This conclusion does not require unregularized QES
existence at any perturbed state, or a finite scaled
slope bound on the base solution. It is convergence
of regularized derivatives, not an interchange of
limits that would assert differentiability of the
unregularized infimum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regularized_state_solution_sequence {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    actualRegularizedStateSolution H P F eps (vanishing_primal_regularizer_pos n)=
      actualRegularizedPrimalSequence H P F eps n := rfl

theorem actual_regularized_affine_line_deriv_eq_height_work {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps l : ℝ} (E : 0<eps) (L : 0<l):
    deriv (actualRegularizedAffineLineValue H P F G eps L) 0 =
      eps*inner ℝ G (periodicHeightOperator H P (actualRegularizedStateSolution H P F eps L)) :=
  (actual_regularized_affine_line_hasDerivAt H P F G E L).deriv

theorem actual_vanishing_regularizer_state_derivative_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    Tendsto (fun n:ℕ=>
      deriv (actualRegularizedAffineLineValue H P F G eps (vanishing_primal_regularizer_pos n)) 0)
      atTop (𝓝 (eps*inner ℝ G (periodicHeightOperator H P u))) := by
  have A:=actual_regularized_primal_strong_convergence_to_attained_qes H P F E u Q
  have C:Continuous (fun v:periodicPhysicalClosure H P=>
      eps*inner ℝ G (periodicHeightOperator H P v)):=
    (continuous_const.inner (periodicHeightOperator H P).continuous).const_mul eps
  apply (C.continuousAt.tendsto.comp A).congr
  intro n
  rw [actual_regularized_affine_line_deriv_eq_height_work H P F G E,
    actual_regularized_state_solution_sequence]
  rfl

#print axioms actual_vanishing_regularizer_state_derivative_limit
end AdS4CFT3.DiskQES.Angular
