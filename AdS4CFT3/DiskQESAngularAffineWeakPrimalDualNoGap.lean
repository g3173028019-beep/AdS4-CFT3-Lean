import AdS4CFT3.DiskQESAngularPenalizedDualOptimalLimit

/-!
# Exact no-gap equality of the original physical generalized-entropy infimum and dual optimum
For a feasible actual affine state, the unique optimal
physical dual current exists. The vanishing quadratic
regularized primal currents and penalized values
converge to it and its true dual cost. The original
(unregularized) primal energies lie between the weak
dual lower bound and the convergent regularized
primal value. Their infimum therefore equals minus
the optimal dual cost, and the regularized physical
primal sequence is a true minimizing sequence for
the original entropy. This proves equality of values,
not attainment by an unregularized QES.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_unnormalized_affine_entropy_dual_lower_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (u : periodicPhysicalClosure H P):
    -actualWeakAreaDualCost j≤physicalUnnormalizedAffineEntropy H P F eps u := by
  have A:=actual_weak_area_fenchel_inequality j u.1 J.1
  have B:=J.2 u
  unfold physicalUnnormalizedAffineEntropy
  linarith only [A,B]

theorem actual_regularized_primal_sequence_original_entropy_upper {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (n : ℕ):
    physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n)≤
      -actualPenalizedDualValueSequence H P F eps n := by
  have A:=actual_regularized_primal_penalized_dual_equality H P F eps
    (vanishing_primal_regularizer_pos n) _ (actual_regularized_primal_sequence_residual H P F eps n)
  change -regularizedPhysicalAffinePrimal H P F eps (vanishingPrimalRegularizer n)
    (actualRegularizedPrimalSequence H P F eps n)=actualPenalizedDualValueSequence H P F eps n at A
  have B:0≤vanishingPrimalRegularizer n*‖actualRegularizedPrimalSequence H P F eps n‖^2/2:=
    div_nonneg (mul_nonneg (vanishing_primal_regularizer_pos n).le (sq_nonneg _)) (by norm_num)
  unfold regularizedPhysicalAffinePrimal at A
  linarith only [A,B]

theorem actual_original_affine_primal_minimizing_sequence_limit {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    Tendsto (fun n=>physicalUnnormalizedAffineEntropy H P F eps (actualRegularizedPrimalSequence H P F eps n)) atTop
      (𝓝 (-actualWeakAreaDualCost j)) := by
  have A: Tendsto (fun n=> -actualPenalizedDualValueSequence H P F eps n) atTop
      (𝓝 (-actualWeakAreaDualCost j)):=(actual_penalized_dual_currents_converge_optimal H P F eps j J M).2.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds A
    (fun n=>actual_unnormalized_affine_entropy_dual_lower_bound H P F eps j J _)
    (actual_regularized_primal_sequence_original_entropy_upper H P F eps)

theorem actual_affine_weak_primal_infimum_eq_optimal_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    sInf (range (physicalUnnormalizedAffineEntropy H P F eps))= -actualWeakAreaDualCost j := by
  let f:=physicalUnnormalizedAffineEntropy H P F eps
  have A:∀u:periodicPhysicalClosure H P,-actualWeakAreaDualCost j≤f u:=
    actual_unnormalized_affine_entropy_dual_lower_bound H P F eps j J
  have B:BddBelow (range f):=⟨-actualWeakAreaDualCost j,by rintro _ ⟨u,rfl⟩;exact A u⟩
  have C:-actualWeakAreaDualCost j≤sInf (range f):=le_csInf (range_nonempty _) (by rintro _ ⟨u,rfl⟩;exact A u)
  have V:=actual_original_affine_primal_minimizing_sequence_limit H P F eps j J M
  have U:sInf (range f)≤ -actualWeakAreaDualCost j:=ge_of_tendsto V (Eventually.of_forall fun n=>
    csInf_le B ⟨actualRegularizedPrimalSequence H P F eps n,rfl⟩)
  exact le_antisymm U C

theorem actual_affine_physical_generalized_entropy_infimum_eq_dual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    sInf (range (fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps))=
      -actualWeakAreaDualCost j/eps := by
  let f:=fun u:periodicPhysicalClosure H P=>actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps
  have A:∀u:periodicPhysicalClosure H P,-actualWeakAreaDualCost j/eps≤f u:=
    actual_affine_qes_dual_lower_bound H P F E j J
  have B:BddBelow (range f):=⟨-actualWeakAreaDualCost j/eps,by rintro _ ⟨u,rfl⟩;exact A u⟩
  have C:-actualWeakAreaDualCost j/eps≤sInf (range f):=le_csInf (range_nonempty _) (by rintro _ ⟨u,rfl⟩;exact A u)
  have V: Tendsto (fun n=>f (actualRegularizedPrimalSequence H P F eps n)) atTop (𝓝 (-actualWeakAreaDualCost j/eps)):=by
    apply ((actual_original_affine_primal_minimizing_sequence_limit H P F eps j J M).div_const eps).congr
    intro n
    unfold f actualExactWeakGeneralizedEntropy actualAffineStateEntropy physicalUnnormalizedAffineEntropy
    field_simp [E.ne']
  have U:sInf (range f)≤ -actualWeakAreaDualCost j/eps:=ge_of_tendsto V (Eventually.of_forall fun n=>
    csInf_le B ⟨actualRegularizedPrimalSequence H P F eps n,rfl⟩)
  exact le_antisymm U C

#print axioms actual_affine_weak_primal_infimum_eq_optimal_dual
#print axioms actual_affine_physical_generalized_entropy_infimum_eq_dual
end AdS4CFT3.DiskQES.Angular
