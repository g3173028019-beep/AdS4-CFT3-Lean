import AdS4CFT3.DiskQESAngularAffinePrimalLowerBoundDualAlternative

/-!
# Explicit physical regularized runaway when no feasible dual current exists
When the independent specified affine state has no
admissible exact divergence-balancing current, its
quadratic-penalty optimal dual values cannot be
bounded. They are monotone, hence diverge to +∞
as λ_n decreases. The actual unregularized physical
entropy of the unique regularized primal sequence
therefore diverges to −∞ (and the genuine regularized
values themselves diverge). This gives a constructive
runaway sequence, not merely an existential lower-bound
obstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_no_feasible_dual_penalty_values_diverge {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (N : ¬∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j):
    Tendsto (actualPenalizedDualValueSequence H P F eps) atTop atTop :=
  tendsto_atTop_atTop_of_monotone' (actual_penalized_dual_values_monotone H P F eps)
    (fun B=>N (actual_exists_feasible_dual_of_bounded_penalty_values H P F eps B))

theorem actual_no_feasible_dual_primal_sequence_runaway {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (N : ¬∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j):
    Tendsto (fun n=>physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n))
      atTop atBot := by
  have A:=actual_no_feasible_dual_penalty_values_diverge H P F eps N
  apply tendsto_atBot.mpr
  intro m
  filter_upwards [tendsto_atTop.mp A (-m)] with n V
  have B:=actual_regularized_primal_sequence_original_entropy_upper H P F eps n
  linarith only [V,B]

theorem actual_no_feasible_dual_regularized_values_runaway {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (N : ¬∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j):
    Tendsto (fun n=>regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
      (actualRegularizedPrimalSequence H P F eps n)) atTop atBot := by
  have A:=actual_no_feasible_dual_penalty_values_diverge H P F eps N
  apply tendsto_atBot.mpr
  intro m
  filter_upwards [tendsto_atTop.mp A (-m)] with n V
  have B:=actual_regularized_primal_penalized_dual_equality H P F eps (vanishing_primal_regularizer_pos n)
    _ (actual_regularized_primal_sequence_residual H P F eps n)
  change -regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
    (actualRegularizedPrimalSequence H P F eps n)=actualPenalizedDualValueSequence H P F eps n at B
  linarith only [B,V]

#print axioms actual_no_feasible_dual_primal_sequence_runaway
end AdS4CFT3.DiskQES.Angular
