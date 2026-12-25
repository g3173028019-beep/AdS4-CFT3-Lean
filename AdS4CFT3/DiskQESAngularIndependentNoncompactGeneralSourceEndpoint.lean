import AdS4CFT3.DiskQESAngularIndependentNoncompactGeneralSourceCertificate

/-!
# Exact full physical dual endpoint for general independent continuous nonuniform state sources
The supplied affine state may extend all the way to
the physical rim and degenerate axis in depth; no
compact support, single angular mode or zero
average is imposed. Every jointly continuous periodic
source with the actual chart bound M and explicit
strict smallness
(εM)²+(4/27)(4π|ε|M)²<1
has a genuine uniformly strict comparison current.
The full optimal measured dual is unique, strictly
subcritical AE, and its actual inverse has finite
geometric area and global weighted L¹ components.
The exact weak generalized entropy infimum is
minus the optimal true dual cost / ε. The separate
primal L² attainment criterion is not silently assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_independent_general_noncompact_state_optimal_dual_finite_area {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    {M : ℝ} (M0 : 0≤M) (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : generalPrescribedSourceSaturationBound eps M<1):
    let F0:=actualPrescribedContinuousStateForce C
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H Q F0 eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H Q F0 eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) ∧
      Integrable (actualDualInverseAreaDensity j) diskMeasure ∧
      (∀i:Fin 2,Integrable (actualDualInverseComponent j i) diskMeasure) ∧
      sInf (range (fun u:periodicPhysicalClosure H Q=>actualExactWeakGeneralizedEntropy H Q (actualAffineStateEntropy F0) u eps))=
        -actualWeakAreaDualCost j/eps := by
  dsimp only
  let F0:=actualPrescribedContinuousStateForce C
  obtain ⟨k,K,G⟩:=actual_general_prescribed_noncompact_source_strict_certificate C P M0 U H Q E T
  obtain ⟨j,J,W⟩:=actual_physical_affine_dual_minimum_exists_unique H Q F0 eps ⟨k,K⟩
  have D:0<1-generalPrescribedSourceSaturationBound eps M:=sub_pos.mpr T
  have G0:=actual_optimal_dual_positive_gap_of_strict_feasible H Q F0 eps j k J.1 K J.2 D G
  have I:=actual_strict_feasible_optimal_inverse_finite_area H Q F0 eps j k J.1 K J.2 D G
  refine ⟨j,⟨J.1,J.2,G0,I,fun i=>actual_dual_inverse_component_L1_of_finite_area I i,
    actual_affine_physical_generalized_entropy_infimum_eq_dual H Q F0 E j J.1 J.2⟩,?_⟩
  intro w V
  exact W w ⟨V.1,V.2.1⟩

#print axioms actual_independent_general_noncompact_state_optimal_dual_finite_area
end AdS4CFT3.DiskQES.Angular
