import AdS4CFT3.DiskQESAngularPrimalRegularizationNormMonotonicity

/-!
# Actual regularization norms and distance are controlled by an existing exact primal
If an exact affine QES is attained, its actual entropy
is globally minimizing by exact Fenchel equality.
Comparison with its regularized minimizing sequence
bounds the latter's genuine weighted gradient norm
by the attained gradient norm. The exact strong
midpoint inequality additionally controls
‖u_n−u*‖² by 2(‖u*‖²−‖u_n‖²), uniformly in λ.
No fictitious unregularized strong convexity is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_exact_qes_unnormalized_entropy_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    ∀v,physicalUnnormalizedAffineEntropy H P F eps u≤physicalUnnormalizedAffineEntropy H P F eps v := by
  let j:=exactWeakAreaForceVector u.1
  have J:=actual_exact_affine_qes_current_certificate H P F E.ne' u Q
  have A:=actual_weak_area_fenchel_equality u.1
  have B:=J.2 u
  have C:physicalUnnormalizedAffineEntropy H P F eps u= -actualWeakAreaDualCost j:=by
    unfold physicalUnnormalizedAffineEntropy
    linarith only [A,B]
  intro v
  rw [C]
  exact actual_unnormalized_affine_entropy_dual_lower_bound H P F eps j J v

theorem actual_regularized_primal_norm_le_exact_qes {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    ‖actualRegularizedPrimalSequence H P F eps n‖^2≤‖u‖^2 := by
  let v:=actualRegularizedPrimalSequence H P F eps n
  let l:=vanishingPrimalRegularizer n
  have A:=actual_exact_qes_unnormalized_entropy_minimum H P F E u Q v
  have B:=actual_regularized_primal_sequence_minimum H P F eps n u
  change regularizedPhysicalAffinePrimal H P F eps l v≤regularizedPhysicalAffinePrimal H P F eps l u at B
  unfold regularizedPhysicalAffinePrimal at B
  have C:l*‖v‖^2≤l*‖u‖^2:=by linarith only [A,B]
  exact le_of_mul_le_mul_left C (vanishing_primal_regularizer_pos n)

theorem actual_regularized_primal_distance_to_exact_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    ‖actualRegularizedPrimalSequence H P F eps n-u‖^2≤
      2*(‖u‖^2-‖actualRegularizedPrimalSequence H P F eps n‖^2) := by
  let v:=actualRegularizedPrimalSequence H P F eps n
  let l:=vanishingPrimalRegularizer n
  have A:=actual_exact_qes_unnormalized_entropy_minimum H P F E u Q v
  have B:=actual_regularized_physical_primal_midpoint_strong H P F eps (vanishing_primal_regularizer_pos n) v u
  have C:=actual_regularized_primal_sequence_minimum H P F eps n ((1/2:ℝ) • (v+u))
  change regularizedPhysicalAffinePrimal H P F eps l v≤regularizedPhysicalAffinePrimal H P F eps l ((1/2:ℝ) • (v+u)) at C
  have K:l*‖v-u‖^2/8≤(regularizedPhysicalAffinePrimal H P F eps l u-
      regularizedPhysicalAffinePrimal H P F eps l v)/2:=by
    change regularizedPhysicalAffinePrimal H P F eps l ((1/2:ℝ) • (v+u))+l*‖v-u‖^2/8≤
      (regularizedPhysicalAffinePrimal H P F eps l v+regularizedPhysicalAffinePrimal H P F eps l u)/2 at B
    linarith only [B,C]
  unfold regularizedPhysicalAffinePrimal at K
  have R:l*‖v-u‖^2≤l*(2*(‖u‖^2-‖v‖^2)):=by linarith only [A,K]
  exact le_of_mul_le_mul_left R (vanishing_primal_regularizer_pos n)

#print axioms actual_regularized_primal_norm_le_exact_qes
#print axioms actual_regularized_primal_distance_to_exact_qes
end AdS4CFT3.DiskQES.Angular
