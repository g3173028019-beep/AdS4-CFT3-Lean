import AdS4CFT3.DiskQESAngularIndependentGeneralCompactSourceCertificate

/-!
# Exact physical dual and finite-area endpoint for arbitrary independent compact nonuniform state
No circular mean-zero requirement remains. Any actual
continuous compact-interior periodic source, with a
true uniform magnitude bound M and strict smallness
(εM)²+(4/27)(4π|ε|M)²<1,
possesses a genuine strictly feasible comparison
and unique exact optimal physical dual current.
The optimizer's gap is positive AE, its inverse
has true finite geometric area and global L¹
weighted components. The original full nonlinear
weak generalized entropy infimum equals −B(j*)/ε.
Original primal QES attainment retains its precise
separate true L² energy/gradient-closure criterion.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_independent_general_compact_state_optimal_dual_finite_area {F : ℝ×ℝ→ℝ}
    (C : Continuous F) (P : CirclePeriodicGraph (compactChartGraph F))
    {a₀ b₀ a b : ℝ} (A : 0<a) (L : a<a₀) (B : b<1) (R : b₀<b) (O : a<b)
    (S : ∀x:ℝ×ℝ,x.1∉Icc a₀ b₀→F x=0) {M : ℝ} (M0 : 0≤M)
    (U : ∀t∈Icc (0:ℝ) 1,∀φ∈Icc (0:ℝ) (2*π),|F (t,φ)|≤M)
    {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (Q : CirclePeriodicGraph h) {eps : ℝ} (E : 0<eps)
    (T : generalPrescribedSourceSaturationBound eps M<1):
    let F0:=prescribedMeanZeroPhysicalStateForce C S
    ∃!j:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H Q F0 eps j ∧
      (∀k,PhysicalAffineQESDualCertificate H Q F0 eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k) ∧
      (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) ∧
      Integrable (actualDualInverseAreaDensity j) diskMeasure ∧
      (∀i:Fin 2,Integrable (actualDualInverseComponent j i) diskMeasure) ∧
      sInf (range (fun u:periodicPhysicalClosure H Q=>actualExactWeakGeneralizedEntropy H Q (actualAffineStateEntropy F0) u eps))=
        -actualWeakAreaDualCost j/eps := by
  dsimp only
  let F0:=prescribedMeanZeroPhysicalStateForce C S
  obtain ⟨k,K,G⟩:=actual_general_prescribed_compact_source_strict_certificate C P A L B R O S M0 U H Q E T
  obtain ⟨j,J,W⟩:=actual_physical_affine_dual_minimum_exists_unique H Q F0 eps ⟨k,K⟩
  have D:0<1-generalPrescribedSourceSaturationBound eps M:=sub_pos.mpr T
  have G0:=actual_optimal_dual_positive_gap_of_strict_feasible H Q F0 eps j k J.1 K J.2 D G
  have I:=actual_strict_feasible_optimal_inverse_finite_area H Q F0 eps j k J.1 K J.2 D G
  refine ⟨j,⟨J.1,J.2,G0,I,fun i=>actual_dual_inverse_component_L1_of_finite_area I i,
    actual_affine_physical_generalized_entropy_infimum_eq_dual H Q F0 E j J.1 J.2⟩,?_⟩
  intro w V
  exact W w ⟨V.1,V.2.1⟩

#print axioms actual_independent_general_compact_state_optimal_dual_finite_area
end AdS4CFT3.DiskQES.Angular
