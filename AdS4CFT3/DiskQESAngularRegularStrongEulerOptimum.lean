import AdS4CFT3.DiskQESAngularRegularStrongEulerLocalTest
import AdS4CFT3.DiskQESAngularRegularIntegrableOptimumAttainment

/-! # Regular subcritical optimal inverse solves actual strong interior Euler equation

The regular optimal inverse of a prescribed C² continuous periodic
affine state has already been reconstructed as an actual complete
physical gradient. Its physical weak balance and genuine localized
squared-residual test therefore imply the literal nonlinear momentum
divergence equation at all open physical depth/angle points. Both
normalization and sign are those of the actual generalized entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_optimum_strong_euler_interior {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {F : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 2 F) (PF : CirclePeriodicGraph (compactChartGraph F)) (eps : ℝ)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C.continuous) eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P (actualPrescribedContinuousStateForce C.continuous) eps k→
      actualWeakAreaDualCost j≤actualWeakAreaDualCost k)
    (I : PhysicalDualInverseIntegrable j) (G : ∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x)
    {R A : ℝ×ℝ→ℝ} (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (RR : weakPhysicalUnweightedRadial (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] R)
    (RA : weakPhysicalUnweightedAngular (actualWeakDualIntegrableInverse j I)=ᵐ[diskMeasure] A)
    {t φ : ℝ} (T : t∈Ioo (0:ℝ) 1) (Q : φ∈Ioo (0:ℝ) (2*π)):
    deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
      deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ) := by
  obtain ⟨δ,D,B⟩:=actual_regular_integrable_inverse_uniform_gap I G CR.continuous (CA.of_le (by decide)) PR PA RR RA
  have X:=actual_regular_uniform_gap_integrable_inverse_eq j I D B
  rw [←X] at RR RA
  have S:RegularInversePhysicalSlopeModel (actualWeakDualInverseGradient j D B) R A:=
    ⟨CR.of_le (by decide),CA.of_le (by decide),PR,PA,
      fun t T φ=>actual_regular_optimal_inverse_curl_zero_closed H P _ eps j J M D B CR CA PR PA RR RA T φ,RR,RA⟩
  rw [←actual_weak_dual_inverse_gradient_normalizes j D B] at J
  exact actual_regular_inverse_strong_euler_local_test H P C PF eps S CR CA J T Q

#print axioms actual_regular_optimum_strong_euler_interior
end AdS4CFT3.DiskQES.Angular
