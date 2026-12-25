import AdS4CFT3.DiskQESAngularVanishingPrimalRegularizerSequence

/-!
# Strong convergence of the actual normalized primal currents as λ decreases
If the original affine dual set is feasible, the exact
penalized dual optimal values increase to a bounded
limit. Their midpoint strong convexity, independent
of λ, controls the true current difference by
‖j_m−j_n‖²≤4(P_n−P_m), m≤n. Hence the actual
normalized area currents of the regularized primal
converge strongly in the measured weighted L²
Hilbert space, rather than only weakly or formally.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_penalized_dual_current_difference_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    {m n : ℕ} (N : m≤n):
    ‖actualPenalizedDualCurrentSequence H P F eps m-actualPenalizedDualCurrentSequence H P F eps n‖^2≤
      4*(actualPenalizedDualValueSequence H P F eps n-actualPenalizedDualValueSequence H P F eps m) := by
  let j:=actualPenalizedDualCurrentSequence H P F eps m
  let k:=actualPenalizedDualCurrentSequence H P F eps n
  let l:=vanishingPrimalRegularizer m
  let q:=vanishingPrimalRegularizer n
  have J:=actual_penalized_dual_sequence_admissible H P F eps m
  have K:=actual_penalized_dual_sequence_admissible H P F eps n
  have U:=actual_weak_dual_midpoint_admissible J K
  have A:=actual_penalized_dual_cost_midpoint_strong H P F eps (vanishing_primal_regularizer_pos m) J K
  have B:=actual_penalized_dual_sequence_optimal H P F eps m (physicalDualMidpoint j k) U
  have C:=actual_penalized_dual_cost_antitone_regularizer H P F eps (vanishing_primal_regularizer_pos n)
    (vanishing_primal_regularizer_antitone N) k
  change penalizedPhysicalDualCost H P F eps l (physicalDualMidpoint j k)+‖j-k‖^2/8≤
    (actualPenalizedDualValueSequence H P F eps m+penalizedPhysicalDualCost H P F eps l k)/2 at A
  change penalizedPhysicalDualCost H P F eps l k≤actualPenalizedDualValueSequence H P F eps n at C
  change ‖j-k‖^2≤4*(_-_)
  linarith only [A,B,C]

theorem actual_penalized_dual_currents_cauchy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k):
    CauchySeq (actualPenalizedDualCurrentSequence H P F eps) := by
  let f:=actualPenalizedDualValueSequence H P F eps
  let j:=actualPenalizedDualCurrentSequence H P F eps
  have A:=actual_penalized_dual_values_limit H P F eps k K
  have B:=actual_penalized_dual_values_monotone H P F eps
  have C:=A.cauchySeq
  rw [Metric.cauchySeq_iff] at C ⊢
  intro η η0
  obtain ⟨N,HN⟩:=C (η^2/4) (by positivity)
  refine ⟨N,?_⟩
  intro m M n N0
  wlog O:m≤n generalizing m n
  · rw [dist_comm]
    exact this n N0 m M (le_of_not_ge O)
  have D:=HN n N0 m M
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (B O))] at D
  have E:=actual_penalized_dual_current_difference_bound H P F eps O
  change ‖j m-j n‖^2≤4*(f n-f m) at E
  have R:‖j m-j n‖^2<η^2:=by linarith only [E,D]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp R

theorem actual_penalized_dual_currents_strong_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (k : DiskEnergyHilbert) (K : PhysicalAffineQESDualCertificate H P F eps k):
    ∃j:DiskEnergyHilbert,Tendsto (actualPenalizedDualCurrentSequence H P F eps) atTop (𝓝 j):=
  cauchySeq_tendsto_of_complete (actual_penalized_dual_currents_cauchy H P F eps k K)

#print axioms actual_penalized_dual_currents_strong_limit
end AdS4CFT3.DiskQES.Angular
