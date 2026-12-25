import AdS4CFT3.DiskQESAngularPrimalAttainmentRegularizationNormBound

/-!
# Quantitative physical entropy and normalized-current accuracy at an attained QES

At an actual attained unregularized affine QES with
weighted gradient u*, adding the quadratic regularizer
λ‖u‖²/2 changes the minimum by at most λ‖u*‖²/2.
The identical bound controls the true optimal dual cost
minus the penalized dual optimum. Strong convexity of
the physical dual cost then bounds the normalized
current approximation by
  ‖j_n−j*‖² ≤ 2λ_n‖u*‖².
The actual divergence balance defect has norm at most
λ_n‖u*‖. These are genuine quantitative state-specific
errors in the original physical variational problem,
not an assumed strong convexity of the original primal.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_exact_qes_unnormalized_entropy_dual_eq {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    physicalUnnormalizedAffineEntropy H P F eps u= -actualWeakAreaDualCost (exactWeakAreaForceVector u.1) := by
  have J:=actual_exact_affine_qes_current_certificate H P F E.ne' u Q
  have A:=actual_weak_area_fenchel_equality u.1
  have B:=J.2 u
  unfold physicalUnnormalizedAffineEntropy
  linarith only [A,B]

theorem actual_attained_regularized_minimum_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    0≤regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
      (actualRegularizedPrimalSequence H P F eps n)-physicalUnnormalizedAffineEntropy H P F eps u ∧
    regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
      (actualRegularizedPrimalSequence H P F eps n)-physicalUnnormalizedAffineEntropy H P F eps u
        ≤vanishingPrimalRegularizer n*‖u‖^2/2 := by
  let v:=actualRegularizedPrimalSequence H P F eps n
  let l:=vanishingPrimalRegularizer n
  have A:=actual_exact_qes_unnormalized_entropy_minimum H P F E u Q v
  have B:=actual_regularized_primal_sequence_minimum H P F eps n u
  change regularizedPhysicalAffinePrimal H P F eps l v≤regularizedPhysicalAffinePrimal H P F eps l u at B
  have C:0≤l*‖v‖^2/2:=div_nonneg (mul_nonneg (vanishing_primal_regularizer_pos n).le (sq_nonneg _)) (by norm_num)
  change 0≤regularizedPhysicalAffinePrimal H P F eps l v-physicalUnnormalizedAffineEntropy H P F eps u ∧
    regularizedPhysicalAffinePrimal H P F eps l v-physicalUnnormalizedAffineEntropy H P F eps u≤l*‖u‖^2/2
  unfold regularizedPhysicalAffinePrimal at *
  exact ⟨by linarith only [A,C],by linarith only [B]⟩

theorem actual_attained_penalized_dual_value_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    0≤actualWeakAreaDualCost (exactWeakAreaForceVector u.1)-actualPenalizedDualValueSequence H P F eps n ∧
    actualWeakAreaDualCost (exactWeakAreaForceVector u.1)-actualPenalizedDualValueSequence H P F eps n
      ≤vanishingPrimalRegularizer n*‖u‖^2/2 := by
  have A:=actual_regularized_primal_penalized_dual_equality H P F eps
    (vanishing_primal_regularizer_pos n) _ (actual_regularized_primal_sequence_residual H P F eps n)
  change -regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
    (actualRegularizedPrimalSequence H P F eps n)=actualPenalizedDualValueSequence H P F eps n at A
  have B:=actual_attained_regularized_minimum_error H P F E u Q n
  rw [actual_exact_qes_unnormalized_entropy_dual_eq H P F E u Q] at B
  exact ⟨by linarith only [A,B.1],by linarith only [A,B.2]⟩

theorem actual_attained_penalized_dual_current_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    ‖actualPenalizedDualCurrentSequence H P F eps n-exactWeakAreaForceVector u.1‖^2≤
      2*vanishingPrimalRegularizer n*‖u‖^2 := by
  let j:=actualPenalizedDualCurrentSequence H P F eps n
  let k:=exactWeakAreaForceVector u.1
  let l:=vanishingPrimalRegularizer n
  have J:=actual_penalized_dual_sequence_admissible H P F eps n
  have K:=actual_exact_affine_qes_current_certificate H P F E.ne' u Q
  have A:=actual_penalized_dual_cost_midpoint_strong H P F eps (vanishing_primal_regularizer_pos n) J K.1
  have B:=actual_penalized_dual_sequence_optimal H P F eps n (physicalDualMidpoint j k)
    (actual_weak_dual_midpoint_admissible J K.1)
  have C:=actual_penalized_dual_cost_of_feasible H P F eps l k K
  change penalizedPhysicalDualCost H P F eps l (physicalDualMidpoint j k)+‖j-k‖^2/8≤
    (actualPenalizedDualValueSequence H P F eps n+penalizedPhysicalDualCost H P F eps l k)/2 at A
  rw [C] at A
  have D:‖j-k‖^2≤4*(actualWeakAreaDualCost k-actualPenalizedDualValueSequence H P F eps n):=by
    linarith only [A,B]
  have R:actualWeakAreaDualCost k-actualPenalizedDualValueSequence H P F eps n≤l*‖u‖^2/2:=
    (actual_attained_penalized_dual_value_error H P F E u Q n).2
  change ‖j-k‖^2≤2*l*‖u‖^2
  linarith only [D,R]

theorem actual_attained_penalized_dual_balance_error {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0) (n : ℕ):
    ‖physicalDualBalanceResidual H P F eps (actualPenalizedDualCurrentSequence H P F eps n)‖≤
      vanishingPrimalRegularizer n*‖u‖ := by
  have A:=actual_regularized_primal_dual_balance_defect H P F eps (vanishingPrimalRegularizer n)
    _ (actual_regularized_primal_sequence_residual H P F eps n)
  change physicalDualBalanceResidual H P F eps (actualPenalizedDualCurrentSequence H P F eps n)=
    -(vanishingPrimalRegularizer n • actualRegularizedPrimalSequence H P F eps n) at A
  rw [A,norm_neg,norm_smul,Real.norm_of_nonneg (vanishing_primal_regularizer_pos n).le]
  have B:=actual_regularized_primal_norm_le_exact_qes H P F E u Q n
  have C:= (sq_le_sq₀ (norm_nonneg (actualRegularizedPrimalSequence H P F eps n)) (norm_nonneg u)).mp B
  exact mul_le_mul_of_nonneg_left C (vanishing_primal_regularizer_pos n).le

#print axioms actual_attained_penalized_dual_current_error
#print axioms actual_attained_penalized_dual_balance_error
end AdS4CFT3.DiskQES.Angular
