import AdS4CFT3.DiskQESAngularRegularRimCutStrongEnergy
import AdS4CFT3.DiskQESAngularWeakDualInversePhysicalQES

/-! # Exact full periodic QES attainment for regular uniformly subcritical optimal inverses

For an actual affine-state minimizing physical dual current with a
uniform gap and C³ periodic unweighted inverse representatives,
classical compatibility is a consequence of dual optimality. The rim
trace follows from finite physical weighted energy. The reconstructed
primitive's rational rim cutoffs are actual cubic-rim finite-energy
periodic tests and converge strongly to the inverse gradient.
Consequently the exact area current returns the minimizing physical
dual certificate, the full nonlinear QES residual is zero, and the
original generalized entropy attains its exact dual value.

This is conditional on the supplied regularity of the actual optimum,
not a general smoothness or existence theorem for arbitrary QFT states.
It removes the separate abstract inverse-gradient closure requirement
for the regular subcritical class, retaining the full periodic test space.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_optimal_inverse_mem_physical_closure {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A):
    actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P := by
  refine regular_compatible_inverse_mem_periodic_physical_closure H P
    ⟨CR.of_le (by decide),CA.of_le (by decide),PR,PA,?_,RR,RA⟩
  intro t T φ
  exact actual_regular_optimal_inverse_curl_zero_closed H P F eps j J M D G CR CA PR PA RR RA T φ

theorem actual_regular_optimal_inverse_exact_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0 :=
  actual_weak_dual_inverse_physical_qes_unique H P F E j J D G
    (actual_regular_optimal_inverse_mem_physical_closure H P F eps j J M D G CR CA PR PA RR RA)

theorem actual_regular_optimal_inverse_entropy_attainment {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualInverseGradient j D G)=ᵐ[diskMeasure] A):
    ∃u:periodicPhysicalClosure H P, u.1=actualWeakDualInverseGradient j D G ∧
      exactPeriodicQESResidual H P u F eps=0 ∧
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps= -actualWeakAreaDualCost j/eps ∧
      ∀v:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps≤
          actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps := by
  have K:=actual_regular_optimal_inverse_mem_physical_closure H P F eps j J M D G CR CA PR PA RR RA
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,K⟩
  refine ⟨u,rfl,actual_weak_dual_inverse_physical_qes_residual H P F E j J D G K,?_⟩
  exact actual_weak_dual_inverse_physical_entropy_minimum H P F E j J D G K

#print axioms actual_regular_optimal_inverse_exact_qes
#print axioms actual_regular_optimal_inverse_entropy_attainment
end AdS4CFT3.DiskQES.Angular
