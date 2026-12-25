import AdS4CFT3.DiskQESAngularPenalizedDualStrongCurrentConvergence

/-!
# Exact feasible limit of the vanishing-regularization physical currents
The nonnegative penalized state-current cost and a
feasible comparison current bound the genuine full
divergence mismatch squared by 2λ times the comparison
dual cost. This tends to zero. The strongly convergent
measured current therefore retains saturation and
satisfies the complete periodic affine divergence
balance exactly, with no pointwise regularity claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_penalized_dual_mismatch_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k) (n : ℕ):
    ‖physicalDualBalanceResidual H P F eps (actualPenalizedDualCurrentSequence H P F eps n)‖^2≤
      2*vanishingPrimalRegularizer n*actualWeakAreaDualCost k := by
  let j:=actualPenalizedDualCurrentSequence H P F eps n
  let l:=vanishingPrimalRegularizer n
  have L:=vanishing_primal_regularizer_pos n
  have A:=actual_penalized_dual_values_bound H P F eps k K n
  have B:=actual_weak_dual_cost_nonneg j (actual_penalized_dual_sequence_admissible H P F eps n)
  change actualWeakAreaDualCost j+‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)≤actualWeakAreaDualCost k at A
  have Q:‖physicalDualBalanceResidual H P F eps j‖^2/(2*l)≤actualWeakAreaDualCost k:=by linarith only [A,B]
  change ‖physicalDualBalanceResidual H P F eps j‖^2≤2*l*actualWeakAreaDualCost k
  exact ((div_le_iff₀ (mul_pos (by norm_num) L)).mp Q).trans_eq (by ring)

theorem actual_penalized_dual_limit_feasible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k) {j : DiskEnergyHilbert}
    (L : Tendsto (actualPenalizedDualCurrentSequence H P F eps) atTop (𝓝 j)):
    PhysicalAffineQESDualCertificate H P F eps j := by
  apply (actual_physical_dual_certificate_iff_balance_zero H P F eps j).mpr
  refine ⟨actual_scaled_slope_bound_strong_limit L (actual_penalized_dual_sequence_admissible H P F eps),?_⟩
  let r:=physicalDualBalanceResidual H P F eps
  have A:Tendsto (fun n=>r (actualPenalizedDualCurrentSequence H P F eps n)) atTop (𝓝 (r j)):=
    (actual_physical_dual_balance_continuous H P F eps).continuousAt.tendsto.comp L
  have B:=A.norm.pow 2
  have C:Tendsto (fun n=>2*vanishingPrimalRegularizer n*actualWeakAreaDualCost k) atTop (𝓝 (0:ℝ)):=by
    simpa only [mul_zero,zero_mul] using (vanishing_primal_regularizer_limit.const_mul 2).mul_const (actualWeakAreaDualCost k)
  have D:‖r j‖^2≤0:=le_of_tendsto_of_tendsto B C (Eventually.of_forall
    (actual_penalized_dual_mismatch_bound H P F eps k K))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm D (sq_nonneg _)))

theorem actual_penalized_dual_cost_le_value {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    actualWeakAreaDualCost (actualPenalizedDualCurrentSequence H P F eps n)≤actualPenalizedDualValueSequence H P F eps n := by
  unfold actualPenalizedDualValueSequence penalizedPhysicalDualCost
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (vanishing_primal_regularizer_pos n).le))

#print axioms actual_penalized_dual_limit_feasible
end AdS4CFT3.DiskQES.Angular
