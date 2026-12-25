import AdS4CFT3.DiskQESAngularAffinePrimalLowerBoundDualAlternative

/-!
# True physical primal gradient norm grows monotonically as regularization is removed
Comparing exact minimizing inequalities at two positive
quadratic regularization parameters shows the actual
primal gradient norm is larger at the smaller λ.
Thus the genuine energy norm of the vanishing-λ
physical minimizing sequence is nondecreasing.
This estimate does not assume an unregularized
primal minimizer or global area coercivity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem vanishing_primal_regularizer_strict_antitone:StrictAnti vanishingPrimalRegularizer := by
  intro m n N
  unfold vanishingPrimalRegularizer
  have A:(m:ℝ)<n:=by exact_mod_cast N
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [A])

theorem actual_regularized_primal_norm_square_monotonicity {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {l q : ℝ} (N : q<l) (u v : periodicPhysicalClosure H P)
    (U : ∀w,regularizedPhysicalAffinePrimal H P F eps l u≤regularizedPhysicalAffinePrimal H P F eps l w)
    (V : ∀w,regularizedPhysicalAffinePrimal H P F eps q v≤regularizedPhysicalAffinePrimal H P F eps q w):
    ‖u‖^2≤‖v‖^2 := by
  have A:=U v
  have B:=V u
  unfold regularizedPhysicalAffinePrimal at A B
  have C:(l-q)*(‖u‖^2-‖v‖^2)≤0:=by linarith only [A,B]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right C (sub_pos.mpr N))

theorem actual_regularized_primal_sequence_norm_square_monotone {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    Monotone (fun n=>‖actualRegularizedPrimalSequence H P F eps n‖^2) := by
  intro m n N
  by_cases E:m=n
  · subst n
    exact le_rfl
  · exact actual_regularized_primal_norm_square_monotonicity H P F eps
      (vanishing_primal_regularizer_strict_antitone (lt_of_le_of_ne N E))
      _ _ (actual_regularized_primal_sequence_minimum H P F eps m)
      (actual_regularized_primal_sequence_minimum H P F eps n)

#print axioms actual_regularized_primal_sequence_norm_square_monotone
end AdS4CFT3.DiskQES.Angular
