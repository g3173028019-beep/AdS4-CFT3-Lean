import AdS4CFT3.DiskQESAngularAffineStateLineCurrentStability
import AdS4CFT3.DiskQESAngularExactAreaLocalStrongSupport

/-!
# Actual primal state Lipschitz under genuine bounded-slope solution premises
For two supplied affine state forces whose actual
complete weak QES solutions both have measured
scaled slope squared ≤1, the exact local strong area
support estimates apply in both directions. Their
true projected residuals remove the area first
variations. The result is
‖u_F−u_G‖≤3 ε‖F−G‖
in the actual full weighted gradient norm (ε>0).
This is conditional on actual solution-specific slope
bounds, not a fictitious global H¹ coercivity or
unconditional arbitrary state existence theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_exact_qes_complete_test_work {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : eps≠0)
    (u v : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0):
    actualWeakAreaDirectionalVariation u.1 v.1+eps*inner ℝ F (periodicHeightOperator H P v)=0 := by
  have A:inner ℝ (exactPeriodicQESResidual H P u F eps) v=0:=by rw [Q,inner_zero_left]
  unfold exactPeriodicQESResidual at A
  rw [inner_add_left,real_inner_smul_left (exactPeriodicAreaForce H P u) v eps⁻¹,
    actual_exact_periodic_area_force_pair,periodic_height_force_pair] at A
  field_simp [E] at A
  linarith only [A]

theorem actual_exact_qes_state_local_strong_support {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1):
    ‖v-u‖^2/(6*eps)≤actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps-
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps := by
  have A:=actual_weak_area_local_strong_support u.1 v.1 U V
  have B:=actual_exact_qes_complete_test_work H P F E.ne' u (v-u) Q
  rw [map_sub,inner_sub_right] at B
  change actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+
    eps*(inner ℝ F (periodicHeightOperator H P v)-inner ℝ F (periodicHeightOperator H P u))=0 at B
  change actualWeakAreaDirectionalVariation u.1 (v.1-u.1)+‖v-u‖^2/6≤
    weakPhysicalAreaDefect v.1-weakPhysicalAreaDefect u.1 at A
  unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy
  apply (div_le_iff₀ (mul_pos (by norm_num) E)).mpr
  field_simp [E.ne']
  linarith only [A,B]

theorem actual_exact_qes_state_gradient_lipschitz {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P)
    (Q : exactPeriodicQESResidual H P u F eps=0) (R : exactPeriodicQESResidual H P v G eps=0)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1):
    ‖v-u‖≤3*eps*‖G-F‖ := by
  have A:=actual_exact_qes_state_local_strong_support H P F E u v Q U V
  have B:=actual_exact_qes_state_local_strong_support H P G E v u R V U
  rw [norm_sub_rev u v] at B
  unfold actualExactWeakGeneralizedEntropy actualAffineStateEntropy at A B
  have C:‖v-u‖^2/(3*eps)≤ inner ℝ (F-G) (periodicHeightOperator H P (v-u)):=by
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
    have S:‖v-u‖^2/(3*eps)=‖v-u‖^2/(6*eps)+‖v-u‖^2/(6*eps):=by ring
    rw [S]
    linarith only [A,B]
  have D:=real_inner_le_norm (F-G) (periodicHeightOperator H P (v-u))
  have R0:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P (v-u)) (norm_nonneg (F-G))
  have L:‖v-u‖^2/(3*eps)≤‖F-G‖*‖v-u‖:=C.trans (D.trans R0)
  rw [norm_sub_rev F G] at L
  by_cases Z:‖v-u‖=0
  · rw [Z];positivity
  · have W:0<‖v-u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm Z)
    have U0:‖v-u‖^2≤(3*eps*‖G-F‖)*‖v-u‖:=
      ((div_le_iff₀ (mul_pos (by norm_num) E)).mp L).trans_eq (by ring)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using U0) W

#print axioms actual_exact_qes_state_gradient_lipschitz
end AdS4CFT3.DiskQES.Angular
