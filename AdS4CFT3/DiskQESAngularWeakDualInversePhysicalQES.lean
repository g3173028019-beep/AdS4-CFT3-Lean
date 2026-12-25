import AdS4CFT3.DiskQESAngularWeakDualInverseGradient
import AdS4CFT3.DiskQESAngularPhysicalDualNormBounds
import AdS4CFT3.DiskQESAngularExactConvexStateGlobalMinimum

/-!
# Exact dual-to-primal QES bridge under actual physical inverse-gradient compatibility
A physical affine dual certificate with uniform positive
saturation gap gives a genuine inverse L² gradient.
If that particular inverse lies in the complete
physical periodic gradient closure, its exact nonlinear
area current is the certificate itself. Consequently
its full projected weak QES residual vanishes, the
solution is unique, and its actual generalized entropy
equals the exact dual lower bound. This isolates the
remaining solution-specific needed physical gradient
compatibility and pointwise gap; dual existence alone
is not conflated with that primal reconstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weak_dual_inverse_physical_qes_residual {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (M : actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P):
    exactPeriodicQESResidual H P ⟨actualWeakDualInverseGradient j D G,M⟩ F eps=0 := by
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,M⟩
  let r:=exactPeriodicQESResidual H P u F eps
  have A:inner ℝ r r=0:=by
    change inner ℝ (eps⁻¹ • exactPeriodicAreaForce H P u+periodicHeightForce H P F) r=0
    rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) r eps⁻¹,
      actual_exact_periodic_area_force_pair,periodic_height_force_pair,←exact_weak_area_force_pair]
    change eps⁻¹*inner ℝ (exactWeakAreaForceVector (actualWeakDualInverseGradient j D G)) r.1+
      inner ℝ F (periodicHeightOperator H P r)=0
    rw [actual_weak_dual_inverse_gradient_normalizes j D G]
    field_simp [E.ne']
    linarith only [J.2 r]
  rw [real_inner_self_eq_norm_sq] at A
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp A)

theorem actual_weak_dual_inverse_physical_qes_unique {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (M : actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P):
    ∃!u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u F eps=0 := by
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,M⟩
  have A:=actual_weak_dual_inverse_physical_qes_residual H P F E j J D G M
  refine ⟨u,A,?_⟩
  intro v V
  exact exact_monotone_state_qes_unique H P (fun _=>F) (by intro x y;simp) E v u V A

theorem actual_weak_dual_inverse_physical_entropy_minimum {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    {δ : ℝ} (D : 0<δ) (G : ∀ᵐx ∂diskMeasure,δ≤actualWeakDualGap j x)
    (M : actualWeakDualInverseGradient j D G∈periodicPhysicalClosure H P):
    let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,M⟩
    actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps= -actualWeakAreaDualCost j/eps ∧
      ∀v:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps≤
          actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps := by
  dsimp only
  let u:periodicPhysicalClosure H P:=⟨actualWeakDualInverseGradient j D G,M⟩
  have A:=actual_weak_dual_inverse_physical_qes_residual H P F E j J D G M
  have B:=actual_exact_affine_qes_dual_attainment H P F E u A
  have C:exactWeakAreaForceVector u.1=j:=actual_weak_dual_inverse_gradient_normalizes j D G
  have Q:=B.2.1
  rw [C] at Q
  refine ⟨Q,?_⟩
  intro v
  rw [Q]
  exact actual_affine_qes_dual_lower_bound H P F E j J v

#print axioms actual_weak_dual_inverse_physical_qes_unique
#print axioms actual_weak_dual_inverse_physical_entropy_minimum
end AdS4CFT3.DiskQES.Angular
