import AdS4CFT3.DiskQESAngularPenalizedDualFeasibleLimit

/-!
# Exact penalty values converge to the true optimal physical dual cost
The strongly convergent normalized current sequence
has a feasible physical limit, and its actual costs
are nonnegative and bounded by the convergent penalty
values. A real compact subsequence of these costs and
the previously proved genuine Fatou lower
semicontinuity give the limiting dual cost inequality.
The feasible comparison bound in the reverse direction
then yields equality and true global dual optimality.
This is a complete physical dual convergence result,
not an assertion of unregularized primal attainment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_penalized_dual_limit_cost_le_value_limit {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k) {j : DiskEnergyHilbert}
    (L : Tendsto (actualPenalizedDualCurrentSequence H P F eps) atTop (𝓝 j)):
    actualWeakAreaDualCost j≤⨆ n,actualPenalizedDualValueSequence H P F eps n := by
  let z:=actualPenalizedDualCurrentSequence H P F eps
  let v:=actualPenalizedDualValueSequence H P F eps
  let p:=⨆ n,v n
  have V:Tendsto v atTop (𝓝 p):=actual_penalized_dual_values_limit H P F eps k K
  have A:∀n:ℕ,actualWeakAreaDualCost (z n)∈Icc (0:ℝ) (actualWeakAreaDualCost k):=by
    intro n
    exact ⟨actual_weak_dual_cost_nonneg _ (actual_penalized_dual_sequence_admissible H P F eps n),
      (actual_penalized_dual_cost_le_value H P F eps n).trans (actual_penalized_dual_values_bound H P F eps k K n)⟩
  obtain ⟨c,C,r,R,S⟩:=isCompact_Icc.tendsto_subseq A
  have T:Tendsto (fun n=>actualWeakAreaDualCost (z (r n))) atTop (𝓝 c):=S
  have J:actualWeakAreaDualCost j≤c:=
    actual_weak_dual_cost_lower_semicont_of_cost_limit (L.comp R.tendsto_atTop)
      (fun n=>actual_penalized_dual_sequence_admissible H P F eps (r n)) T
  have N:c≤p:=le_of_tendsto_of_tendsto T (V.comp R.tendsto_atTop) (Eventually.of_forall fun n=>
    actual_penalized_dual_cost_le_value H P F eps (r n))
  exact J.trans N

theorem actual_penalized_dual_value_limit_le_every_feasible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k):
    (⨆ n,actualPenalizedDualValueSequence H P F eps n)≤actualWeakAreaDualCost k :=
  ciSup_le (actual_penalized_dual_values_bound H P F eps k K)

theorem actual_penalized_dual_limit_optimal {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k) {j : DiskEnergyHilbert}
    (L : Tendsto (actualPenalizedDualCurrentSequence H P F eps) atTop (𝓝 j)):
    PhysicalAffineQESDualCertificate H P F eps j ∧
      actualWeakAreaDualCost j=(⨆ n,actualPenalizedDualValueSequence H P F eps n) ∧
      ∀w,PhysicalAffineQESDualCertificate H P F eps w→actualWeakAreaDualCost j≤actualWeakAreaDualCost w := by
  have A:=actual_penalized_dual_limit_feasible H P F eps k K L
  have B:=actual_penalized_dual_limit_cost_le_value_limit H P F eps k K L
  have C:=actual_penalized_dual_value_limit_le_every_feasible H P F eps j A
  exact ⟨A,le_antisymm B C,fun w W=>B.trans (actual_penalized_dual_value_limit_le_every_feasible H P F eps w W)⟩

theorem actual_penalized_dual_currents_converge_optimal {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert)
    (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    Tendsto (actualPenalizedDualCurrentSequence H P F eps) atTop (𝓝 j) ∧
      Tendsto (actualPenalizedDualValueSequence H P F eps) atTop (𝓝 (actualWeakAreaDualCost j)) := by
  obtain ⟨k,L⟩:=actual_penalized_dual_currents_strong_limit H P F eps j J
  obtain ⟨K,B,U⟩:=actual_penalized_dual_limit_optimal H P F eps j J L
  have N:k=j:=actual_affine_dual_minimum_unique H P F eps K J U M
  rw [N] at L B
  refine ⟨L,?_⟩
  rw [B]
  exact actual_penalized_dual_values_limit H P F eps j J

#print axioms actual_penalized_dual_currents_converge_optimal
end AdS4CFT3.DiskQES.Angular
