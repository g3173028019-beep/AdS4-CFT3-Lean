import AdS4CFT3.DiskQESAngularWeakAreaFenchelDual
import AdS4CFT3.DiskQESAngularExcessAffineForceUnboundedEntropy

/-!
# Exact full-space affine QES dual certificate and attained duality
For a supplied measured affine state force, a physical
dual current obeys pointwise saturation and all-periodic
weak divergence balance. Any such current gives a
finite rigorous lower bound on the full generalized
entropy, even absent a compatible gradient or existence
theorem. If an exact QES exists, its genuine normalized
area current supplies a saturated-duality equality:
the primal value equals minus the exact dual cost / ε.
The current therefore maximizes the dual lower bound.
No unproved strong duality or arbitrary QFT premise.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def PhysicalAffineQESDualCertificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (eps : ℝ) (j : DiskEnergyHilbert):Prop:=
  PhysicalDualCurrentAdmissible j ∧
    ∀v:periodicPhysicalClosure H P, inner ℝ j v.1+eps*inner ℝ F (periodicHeightOperator H P v)=0

theorem actual_affine_qes_dual_lower_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (j : DiskEnergyHilbert) (J : PhysicalAffineQESDualCertificate H P F eps j)
    (v : periodicPhysicalClosure H P):
    -actualWeakAreaDualCost j/eps≤actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps := by
  have A:=actual_weak_area_fenchel_inequality j v.1 J.1
  have B:=J.2 v
  unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy
  apply (div_le_iff₀ E).mpr
  field_simp [E.ne']
  linarith only [A,B]

theorem actual_exact_affine_qes_current_certificate {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : eps≠0)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    PhysicalAffineQESDualCertificate H P F eps (exactWeakAreaForceVector u.1) := by
  refine ⟨actual_weak_area_force_vector_admissible u.1,?_⟩
  intro v
  have R:inner ℝ (exactPeriodicQESResidual H P u F eps) v=0:=by rw [Q,inner_zero_left]
  unfold exactPeriodicQESResidual at R
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair] at R
  rw [exact_weak_area_force_pair]
  field_simp [E] at R
  linarith only [R]

theorem actual_exact_affine_qes_dual_attainment {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    let j:=exactWeakAreaForceVector u.1
    PhysicalAffineQESDualCertificate H P F eps j ∧
    actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps= -actualWeakAreaDualCost j/eps ∧
    ∀k:DiskEnergyHilbert,PhysicalAffineQESDualCertificate H P F eps k→
      actualWeakAreaDualCost j≤actualWeakAreaDualCost k := by
  dsimp only
  let j:=exactWeakAreaForceVector u.1
  have J:=actual_exact_affine_qes_current_certificate H P F E.ne' u Q
  have D:=actual_weak_area_fenchel_equality u.1
  have B:=J.2 u
  have V:actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps= -actualWeakAreaDualCost j/eps:=by
    unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy
    field_simp [E.ne']
    linarith only [D,B]
  refine ⟨J,V,?_⟩
  intro k K
  have L:=actual_affine_qes_dual_lower_bound H P F E k K u
  rw [V] at L
  have T: -actualWeakAreaDualCost k≤-actualWeakAreaDualCost j:=(div_le_div_iff_of_pos_right E).mp L
  linarith only [T]

#print axioms actual_affine_qes_dual_lower_bound
#print axioms actual_exact_affine_qes_dual_attainment
end AdS4CFT3.DiskQES.Angular
