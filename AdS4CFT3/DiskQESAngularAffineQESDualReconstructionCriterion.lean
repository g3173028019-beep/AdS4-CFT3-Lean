import AdS4CFT3.DiskQESAngularWeakDualInverseIntegrable
import AdS4CFT3.DiskQESAngularPhysicalDualNormBounds

/-!
# Necessary and sufficient physical dual reconstruction criterion for exact affine QES
An exact full periodic weak QES exists precisely when
there is a feasible physical dual current with positive
gap AE, genuinely L² inverse weighted components,
and inverse gradient belonging to the actual complete
periodic physical gradient closure. Necessity uses the
true nonlinear current of a weak solution and its exact
roundtrip, including potentially unbounded scaled slopes.
Sufficiency follows from the exact residual and dual
balance; any such current is the unique dual minimizer.
This identifies the precise remaining reconstruction
issues for prescribed states rather than assuming global
H¹ coercivity, uniform gap, or unproved smoothness.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_physical_dual_normalized_gradient_residual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (N : exactWeakAreaForceVector u.1=j):
    exactPeriodicQESResidual H P u F eps=0 := by
  let r:=exactPeriodicQESResidual H P u F eps
  have A:inner ℝ r r=0:=by
    change inner ℝ (eps⁻¹ • exactPeriodicAreaForce H P u+periodicHeightForce H P F) r=0
    rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) r eps⁻¹,
      actual_exact_periodic_area_force_pair,periodic_height_force_pair,←exact_weak_area_force_pair,N]
    field_simp [E.ne']
    linarith only [J.2 r]
  rw [real_inner_self_eq_norm_sq] at A
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)

def PhysicalAffineDualPrimalReconstructible {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert):Prop:=
  PhysicalAffineQESDualCertificate H P F eps j ∧
    (∀ᵐx ∂diskMeasure,0<actualWeakDualGap j x) ∧
    ∃I:PhysicalDualInverseIntegrable j,actualWeakDualIntegrableInverse j I∈periodicPhysicalClosure H P

theorem actual_affine_qes_iff_dual_primal_reconstructible {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps):
    (∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0)↔
      ∃j:DiskEnergyHilbert,PhysicalAffineDualPrimalReconstructible H P F eps j := by
  constructor
  · rintro ⟨u,U⟩
    let j:=exactWeakAreaForceVector u.1
    have J:=actual_exact_affine_qes_current_certificate H P F E.ne' u U
    refine ⟨j,J,actual_weak_area_force_gap_positive_ae u.1,actual_weak_area_force_inverse_integrable u.1,?_⟩
    rw [actual_weak_area_force_integrable_inverse_roundtrip]
    exact u.2
  · rintro ⟨j,J,G,I,M⟩
    let u:periodicPhysicalClosure H P:=⟨actualWeakDualIntegrableInverse j I,M⟩
    exact ⟨u,actual_physical_dual_normalized_gradient_residual H P F E u j J
      (actual_weak_dual_integrable_inverse_normalizes j I G)⟩

theorem actual_affine_dual_reconstructible_is_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineDualPrimalReconstructible H P F eps j):
    ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k := by
  obtain ⟨D,G,I,M⟩:=J
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualIntegrableInverse j I,M⟩
  have N:exactWeakAreaForceVector u.1=j:=actual_weak_dual_integrable_inverse_normalizes j I G
  have U:=actual_physical_dual_normalized_gradient_residual H P F E u j D N
  have A:∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost (exactWeakAreaForceVector u.1)≤actualWeakAreaDualCost k:=
    (actual_exact_affine_qes_dual_attainment H P F E u U).2.2
  rwa [N] at A

theorem actual_exact_qes_iff_minimizing_dual_reconstructible {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (M : ∀k,PhysicalAffineQESDualCertificate H P F eps k→actualWeakAreaDualCost j≤actualWeakAreaDualCost k):
    (∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0)↔
      PhysicalAffineDualPrimalReconstructible H P F eps j := by
  constructor
  · intro U
    obtain ⟨k,K⟩:=(actual_affine_qes_iff_dual_primal_reconstructible H P F E).mp U
    have E0:=actual_affine_dual_minimum_unique H P F eps J K.1 M
      (actual_affine_dual_reconstructible_is_minimum H P F E k K)
    rwa [E0]
  · intro K
    exact (actual_affine_qes_iff_dual_primal_reconstructible H P F E).mpr ⟨j,K⟩

#print axioms actual_affine_qes_iff_dual_primal_reconstructible
#print axioms actual_exact_qes_iff_minimizing_dual_reconstructible
end AdS4CFT3.DiskQES.Angular
