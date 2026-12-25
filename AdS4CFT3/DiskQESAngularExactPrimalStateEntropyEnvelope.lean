import AdS4CFT3.DiskQESAngularExactPrimalStateLipschitz

/-!
# Exact affine-state entropy response at actual attained finite-slope QES solutions
The first-order on-shell state variation is explicit
height work ⟨G−F,H u_F⟩. For two actual full weak QES
solutions with physical scaled slope squared ≤1,
the true change of minimized generalized entropy
minus that first-order term lies between
−(3ε/2)‖G−F‖² and zero. This is a nonperturbative
support/strong-deficit estimate using the exact area;
it gives a genuine second-order remainder and does
not assume unknown QFT entropy derivatives or prove
arbitrary primal existence.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAffineEnvelopeDefect {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps : ℝ)
    (u v : periodicPhysicalClosure H P):ℝ:=
  actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy G) v eps-
    actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps-
    inner ℝ (G-F) (periodicHeightOperator H P u)

theorem actual_exact_qes_affine_state_envelope_upper {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P) (R : exactPeriodicQESResidual H P v G eps=0):
    actualAffineEnvelopeDefect H P F G eps u v≤0 := by
  let j:=exactWeakAreaForceVector v.1
  obtain ⟨J,B,_⟩:=actual_exact_affine_qes_dual_attainment H P G E v R
  have A:=actual_affine_qes_dual_lower_bound H P G E j J u
  rw [←B] at A
  unfold actualAffineEnvelopeDefect actualExactWeakGeneralizedEntropy actualAffineStateEntropy at *
  rw [inner_sub_left]
  linarith only [A]

theorem actual_exact_qes_affine_state_envelope_lower {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1):
    -(3*eps/2)*‖G-F‖^2≤actualAffineEnvelopeDefect H P F G eps u v := by
  let d:=‖G-F‖
  let r:=‖v-u‖
  have A:=actual_exact_qes_state_local_strong_support H P F E u v Q U V
  have B:=abs_real_inner_le_norm (G-F) (periodicHeightOperator H P (v-u))
  have C:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P (v-u)) (norm_nonneg (G-F))
  have L: -d*r≤ inner ℝ (G-F) (periodicHeightOperator H P (v-u)):=by
    unfold d r
    linarith only [B,C,neg_abs_le (inner ℝ (G-F) (periodicHeightOperator H P (v-u)))]
  have K:-(3*eps/2)*d^2≤r^2/(6*eps)-d*r:=by
    apply le_of_mul_le_mul_right _ (mul_pos (show 0<(6:ℝ) by norm_num) E)
    field_simp [E.ne']
    nlinarith only [sq_nonneg (r-3*eps*d)]
  have E0:actualAffineEnvelopeDefect H P F G eps u v=
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) v eps-
        actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy F) u eps+
        inner ℝ (G-F) (periodicHeightOperator H P (v-u)):=by
    unfold actualAffineEnvelopeDefect actualExactWeakGeneralizedEntropy actualAffineStateEntropy
    simp only [map_sub,inner_sub_right,inner_sub_left]
    ring
  rw [E0]
  exact K.trans (by linarith only [A,L])

theorem actual_exact_qes_affine_state_envelope_remainder {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P) (Q : exactPeriodicQESResidual H P u F eps=0)
    (R : exactPeriodicQESResidual H P v G eps=0)
    (U : ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1)
    (V : ∀ᵐx ∂diskMeasure,x.1^2*((v.1 0 x)^2+(v.1 1 x)^2)≤1):
    |actualAffineEnvelopeDefect H P F G eps u v|≤(3*eps/2)*‖G-F‖^2 := by
  have A:=actual_exact_qes_affine_state_envelope_upper H P F G E u v R
  have B:=actual_exact_qes_affine_state_envelope_lower H P F G E u v Q U V
  rw [abs_of_nonpos A]
  linarith only [B]

#print axioms actual_exact_qes_affine_state_envelope_remainder
end AdS4CFT3.DiskQES.Angular
