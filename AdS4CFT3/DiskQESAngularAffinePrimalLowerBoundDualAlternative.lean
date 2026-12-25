import AdS4CFT3.DiskQESAngularBoundedPenaltyCurrentLimit

/-!
# Full physical affine boundedness alternative: primal lower bound iff feasible dual current
The original complete weak affine entropy is bounded
below if and only if an actual physical measured
L² current satisfies saturation and exact weak
divergence balance. If bounded below, the genuine
regularized primal energies share that bound, so their
exact dual penalty minima are uniformly bounded;
the current-limit construction then supplies a
feasible dual. If no such current exists, the actual
primal is unbounded below. No primal attainment is
asserted by this equivalence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_primal_lower_bound_penalty_values_bddAbove {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (S : BddBelow (range (physicalUnnormalizedAffineEntropy H P F eps))):
    BddAbove (range (actualPenalizedDualValueSequence H P F eps)) := by
  obtain ⟨m,M⟩:=S
  refine ⟨-m,?_⟩
  rintro _ ⟨n,rfl⟩
  have A:m≤physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n):=M ⟨_,rfl⟩
  have B:=actual_regularized_primal_sequence_original_entropy_upper H P F eps n
  linarith only [A,B]

theorem actual_affine_primal_bddBelow_iff_feasible_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ):
    BddBelow (range (physicalUnnormalizedAffineEntropy H P F eps))↔
      ∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j := by
  constructor
  · intro S
    exact actual_exists_feasible_dual_of_bounded_penalty_values H P F eps
      (actual_primal_lower_bound_penalty_values_bddAbove H P F eps S)
  · rintro ⟨j,J⟩
    refine ⟨-actualWeakAreaDualCost j,?_⟩
    rintro _ ⟨u,rfl⟩
    exact actual_unnormalized_affine_entropy_dual_lower_bound H P F eps j J u

theorem actual_affine_generalized_entropy_bddBelow_iff_feasible_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps):
    BddBelow (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps))↔
      ∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j := by
  constructor
  · rintro ⟨m,M⟩
    apply (actual_affine_primal_bddBelow_iff_feasible_dual H P F eps).mp
    refine ⟨m*eps,?_⟩
    rintro _ ⟨u,rfl⟩
    have A:m≤actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps:=M ⟨u,rfl⟩
    unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy at A
    unfold physicalUnnormalizedAffineEntropy
    have B:=mul_le_mul_of_nonneg_right A E.le
    rw [add_mul,div_mul_cancel₀ _ E.ne'] at B
    linarith only [B]
  · rintro ⟨j,J⟩
    refine ⟨-actualWeakAreaDualCost j/eps,?_⟩
    rintro _ ⟨u,rfl⟩
    exact actual_affine_qes_dual_lower_bound H P F E j J u

theorem actual_affine_no_dual_primal_unbounded_below {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (N : ¬∃j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps j):
    ∀m:ℝ,∃u:periodicPhysicalClosure H P,actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps<m := by
  intro m
  by_contra! B
  apply N
  apply (actual_affine_generalized_entropy_bddBelow_iff_feasible_dual H P F E).mp
  refine ⟨m,?_⟩
  rintro _ ⟨u,rfl⟩
  exact B u

#print axioms actual_affine_generalized_entropy_bddBelow_iff_feasible_dual
#print axioms actual_affine_no_dual_primal_unbounded_below
end AdS4CFT3.DiskQES.Angular
