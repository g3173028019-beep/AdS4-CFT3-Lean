import AdS4CFT3.DiskQESAngularRegularIntegrableInverseUniformGap
import AdS4CFT3.DiskQESAngularRegularOptimalInversePrimalAttainment

/-! # Exact full periodic primal attainment for a regular integrable optimal inverse

For the optimal dual field, actual positive AE gap and finite inverse
energy with C³ periodic unweighted representatives suffice; uniform
gap is now a derived property from the actual axial angular trace,
not a separate hypothesis. Hence the weak QES and exact generalized
entropy are genuinely attained under this solution-specific regularity
condition. Arbitrary prescribed-state smoothness and existence of the
finite-energy inverse remain open beyond this class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_integrable_optimum_primal_reconstructible {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (I : PhysicalDualInverseIntegrable j) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] A):
    PhysicalAffineDualPrimalReconstructible H P F eps j := by
  obtain ⟨δ,D,B⟩:=actual_regular_integrable_inverse_uniform_gap I G CR.continuous (CA.of_le (by decide)) PR PA RR RA
  have Q:=actual_regular_uniform_gap_integrable_inverse_eq j I D B
  refine ⟨J,G,I,?_⟩
  rw [←Q] at RR RA ⊢
  exact actual_regular_optimal_inverse_mem_physical_closure H P F eps j J M D B CR CA PR PA RR RA

theorem actual_regular_integrable_optimum_qes_attains_entropy {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (I : PhysicalDualInverseIntegrable j) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] A):
    ∃u:periodicPhysicalClosure H P,u.1=actualWeakDualIntegrableInverse j I ∧
      exactPeriodicQESResidual H P u F eps=0 ∧
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps= -actualWeakAreaDualCost j/eps ∧
      ∀v:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps≤
          actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps := by
  obtain ⟨δ,D,B⟩:=actual_regular_integrable_inverse_uniform_gap I G CR.continuous (CA.of_le (by decide)) PR PA RR RA
  have Q:=actual_regular_uniform_gap_integrable_inverse_eq j I D B
  rw [←Q] at RR RA ⊢
  exact actual_regular_optimal_inverse_entropy_attainment H P F E j J M D B CR CA PR PA RR RA

#print axioms actual_regular_integrable_optimum_qes_attains_entropy
end AdS4CFT3.DiskQES.Angular
