import AdS4CFT3.DiskQESAngularAffineWeakPrimalDualNoGap

/-!
# Finite penalty-value bound suffices for actual feasible dual-current construction
The strong current-difference estimate is independent
of a pre-existing feasible comparison current. Any
uniform finite upper bound on the monotone penalty
values gives a strongly Cauchy actual normalized
current sequence. The genuine divergence defect
again vanishes with λ, and the complete measured
L² limit is a feasible current. This permits
a converse from primal lower boundedness without
assuming a dual solution in advance.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_penalized_currents_cauchy_of_bounded_values {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (B : BddAbove (range (actualPenalizedDualValueSequence H P F eps))):
    CauchySeq (actualPenalizedDualCurrentSequence H P F eps) := by
  let f:=actualPenalizedDualValueSequence H P F eps
  let j:=actualPenalizedDualCurrentSequence H P F eps
  have M:=actual_penalized_dual_values_monotone H P F eps
  have A:=tendsto_atTop_ciSup M B
  have C:=A.cauchySeq
  rw [Metric.cauchySeq_iff] at C ⊢
  intro η η0
  obtain ⟨N,HN⟩:=C (η^2/4) (by positivity)
  refine ⟨N,?_⟩
  intro m M0 n N0
  wlog O:m≤n generalizing m n
  · rw [dist_comm]
    exact this n N0 m M0 (le_of_not_ge O)
  have D:=HN n N0 m M0
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (M O))] at D
  have E:=actual_penalized_dual_current_difference_bound H P F eps O
  change ‖j m-j n‖^2≤4*(f n-f m) at E
  have R:‖j m-j n‖^2<η^2:=by linarith only [D,E]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) η0.le).mp R

theorem actual_penalized_mismatch_bound_of_bounded_values {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps C : ℝ)
    (B : ∀n,actualPenalizedDualValueSequence H P F eps n≤C) (n : ℕ):
    ‖physicalDualBalanceResidual H P F eps (actualPenalizedDualCurrentSequence H P F eps n)‖^2≤
      2*vanishingPrimalRegularizer n*C := by
  let j:=actualPenalizedDualCurrentSequence H P F eps n
  let l:=vanishingPrimalRegularizer n
  have L:=vanishing_primal_regularizer_pos n
  have A:=B n
  have D:=actual_weak_dual_cost_nonneg j (actual_penalized_dual_sequence_admissible H P F eps n)
  change actualWeakAreaDualCost j+‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)≤C at A
  have Q:‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)≤C:=by linarith only [A,D]
  exact ((div_le_iff₀ (mul_pos (by norm_num) L)).mp Q).trans_eq (by ring)

theorem actual_exists_feasible_dual_of_bounded_penalty_values {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (B : BddAbove (range (actualPenalizedDualValueSequence H P F eps))):
    ∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j := by
  obtain ⟨j,J⟩:=cauchySeq_tendsto_of_complete (actual_penalized_currents_cauchy_of_bounded_values H P F eps B)
  obtain ⟨C,U⟩:=B
  have T:∀n,actualPenalizedDualValueSequence H P F eps n≤C:=fun n=>U ⟨n,rfl⟩
  refine ⟨j,(actual_physical_dual_certificate_iff_balance_zero H P F eps j).mpr ⟨?_,?_⟩⟩
  · exact actual_scaled_slope_bound_strong_limit J (actual_penalized_dual_sequence_admissible H P F eps)
  · let r:=physicalDualBalanceResidual H P F eps
    have A:Tendsto (fun n=>r (actualPenalizedDualCurrentSequence H P F eps n)) atTop (𝓝 (r j)):=
      (actual_physical_dual_balance_continuous H P F eps).continuousAt.tendsto.comp J
    have D:=A.norm.pow 2
    have E:Tendsto (fun n=>2*vanishingPrimalRegularizer n*C) atTop (𝓝 (0:ℝ)):=by
      simpa only [zero_mul,mul_zero] using (vanishing_primal_regularizer_limit.const_mul 2).mul_const C
    have L:‖r j‖^2≤0:=le_of_tendsto_of_tendsto D E (Eventually.of_forall
      (actual_penalized_mismatch_bound_of_bounded_values H P F eps C T))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm L (sq_nonneg _)))

#print axioms actual_exists_feasible_dual_of_bounded_penalty_values
end AdS4CFT3.DiskQES.Angular
