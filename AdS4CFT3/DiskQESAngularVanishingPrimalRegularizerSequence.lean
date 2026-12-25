import AdS4CFT3.DiskQESAngularPenalizedDualMidpoint

/-!
# Actual vanishing quadratic regularization sequence and its physical currents
Choose the unique exact complete weak regularized
primal minimizer for λ_n=1/(n+1). Its true normalized
current is the actual penalized dual minimum. The
penalized dual values are nonnegative and monotone
in n, and bounded above by the finite cost of every
feasible current. Consequently their real values
converge under the actual dual feasibility premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def vanishingPrimalRegularizer (n : ℕ):ℝ:=1/((n:ℝ)+1)

theorem vanishing_primal_regularizer_pos (n : ℕ):0<vanishingPrimalRegularizer n:=by
  unfold vanishingPrimalRegularizer;positivity

theorem vanishing_primal_regularizer_antitone:Antitone vanishingPrimalRegularizer := by
  intro m n K
  unfold vanishingPrimalRegularizer
  have A:(m:ℝ)≤n:=by exact_mod_cast K
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [A])

theorem vanishing_primal_regularizer_limit :
    Tendsto vanishingPrimalRegularizer atTop (𝓝 (0:ℝ)):=
  tendsto_one_div_add_atTop_nhds_zero_nat

def actualRegularizedPrimalSequence {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) (n : ℕ):periodicPhysicalClosure H P:=
  Classical.choose (ExistsUnique.exists (actual_regularized_physical_primal_exists_unique H P F eps
    (vanishing_primal_regularizer_pos n)))

theorem actual_regularized_primal_sequence_minimum {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) (n : ℕ) (v : periodicPhysicalClosure H P):
    regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n) (actualRegularizedPrimalSequence H P F eps n)≤
      regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n) v :=
  Classical.choose_spec (ExistsUnique.exists (actual_regularized_physical_primal_exists_unique H P F eps
    (vanishing_primal_regularizer_pos n))) v

theorem actual_regularized_primal_sequence_residual {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    regularizedPhysicalPrimalResidual H P F eps (vanishingPrimalRegularizer n) (actualRegularizedPrimalSequence H P F eps n)=0 :=
  actual_regularized_physical_primal_minimum_residual H P F eps _ _ (actual_regularized_primal_sequence_minimum H P F eps n)

def actualPenalizedDualCurrentSequence {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) (n : ℕ):DiskEnergyHilbert:=
  exactWeakAreaForceVector (actualRegularizedPrimalSequence H P F eps n).1

def actualPenalizedDualValueSequence {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (eps : ℝ) (n : ℕ):ℝ:=
  penalizedPhysicalDualCost H P F eps (vanishingPrimalRegularizer n) (actualPenalizedDualCurrentSequence H P F eps n)

theorem actual_penalized_dual_sequence_admissible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    PhysicalDualCurrentAdmissible (actualPenalizedDualCurrentSequence H P F eps n):=
  actual_weak_area_force_vector_admissible _

theorem actual_penalized_dual_sequence_optimal {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ) (k : DiskEnergyHilbert)
    (K : PhysicalDualCurrentAdmissible k):
    actualPenalizedDualValueSequence H P F eps n≤penalizedPhysicalDualCost H P F eps (vanishingPrimalRegularizer n) k :=
  (actual_regularized_primal_current_minimizes_penalized_dual H P F eps (vanishing_primal_regularizer_pos n)
    _ (actual_regularized_primal_sequence_residual H P F eps n)).2 k K

theorem actual_penalized_dual_values_nonneg {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    0≤actualPenalizedDualValueSequence H P F eps n :=
  actual_physical_dual_penalty_nonneg H P F eps (vanishing_primal_regularizer_pos n) _
    (actual_penalized_dual_sequence_admissible H P F eps n)

theorem actual_penalized_dual_values_monotone {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    Monotone (actualPenalizedDualValueSequence H P F eps) := by
  intro m n N
  let j:=actualPenalizedDualCurrentSequence H P F eps n
  exact (actual_penalized_dual_sequence_optimal H P F eps m j (actual_penalized_dual_sequence_admissible H P F eps n)).trans
    (actual_penalized_dual_cost_antitone_regularizer H P F eps (vanishing_primal_regularizer_pos n)
      (vanishing_primal_regularizer_antitone N) j)

theorem actual_penalized_dual_values_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k) (n : ℕ):
    actualPenalizedDualValueSequence H P F eps n≤actualWeakAreaDualCost k := by
  have A:=actual_penalized_dual_sequence_optimal H P F eps n k K.1
  rwa [actual_penalized_dual_cost_of_feasible H P F eps _ k K] at A

theorem actual_penalized_dual_values_limit {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (k : DiskEnergyHilbert)
    (K : PhysicalAffineQESDualCertificate H P F eps k):
    Tendsto (actualPenalizedDualValueSequence H P F eps) atTop (𝓝 (⨆ n,actualPenalizedDualValueSequence H P F eps n)) := by
  have B:BddAbove (range (actualPenalizedDualValueSequence H P F eps)):=by
    refine ⟨actualWeakAreaDualCost k,?_⟩
    rintro _ ⟨n,rfl⟩
    exact actual_penalized_dual_values_bound H P F eps k K n
  exact tendsto_atTop_ciSup (actual_penalized_dual_values_monotone H P F eps) B

#print axioms actual_penalized_dual_values_limit
end AdS4CFT3.DiskQES.Angular
