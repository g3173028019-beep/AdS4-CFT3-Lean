import AdS4CFT3.DiskQESAngularRegularizedStateStrongSupport

/-!
# Exact unconditional regularized affine-state entropy envelope
For the genuinely regularized physical stationary
minimizers at any two measured forces, λ>0 gives
a true quadratic support deficit. Their minimized
unnormalized physical entropy variation has explicit
first-order height work ε⟨G−F,H u_F⟩ and remainder
between −ε²‖G−F‖²/(2λ) and zero. Unlike the original
primal estimate, this uses no finite-slope condition:
the actual added positive regularizer is responsible
for the quantitative global state perturbation bound.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualRegularizedAffineEnvelopeDefect {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps l : ℝ)
    (u v : periodicPhysicalClosure H P):ℝ:=
  regularizedPhysicalAffinePrimal H P G eps l v-regularizedPhysicalAffinePrimal H P F eps l u-
    eps*inner ℝ (G-F) (periodicHeightOperator H P u)

theorem actual_regularized_affine_envelope_upper {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) (eps l : ℝ)
    (u v : periodicPhysicalClosure H P)
    (V : ∀w,regularizedPhysicalAffinePrimal H P G eps l v≤regularizedPhysicalAffinePrimal H P G eps l w):
    actualRegularizedAffineEnvelopeDefect H P F G eps l u v≤0 := by
  have A:=V u
  unfold actualRegularizedAffineEnvelopeDefect regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy at *
  rw [inner_sub_left]
  linarith only [A]

theorem actual_regularized_affine_envelope_lower {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps l : ℝ}
    (E : 0<eps) (L : 0<l) (u v : periodicPhysicalClosure H P)
    (U : regularizedPhysicalPrimalResidual H P F eps l u=0):
    -(eps^2*‖G-F‖^2)/(2*l)≤actualRegularizedAffineEnvelopeDefect H P F G eps l u v := by
  let d:=‖G-F‖
  let r:=‖v-u‖
  have A:=actual_regularized_primal_stationary_strong_support H P F eps L u v U
  have B:=abs_real_inner_le_norm (G-F) (periodicHeightOperator H P (v-u))
  have C:=mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P (v-u)) (norm_nonneg (G-F))
  have K0: -d*r ≤ inner ℝ (G-F) (periodicHeightOperator H P (v-u)):=by
    unfold d r
    linarith only [B,C,neg_abs_le (inner ℝ (G-F) (periodicHeightOperator H P (v-u)))]
  have K1:=mul_le_mul_of_nonneg_left K0 E.le
  have D:-(eps^2*d^2)/(2*l)≤l*r^2/2-eps*d*r:=by
    apply (div_le_iff₀ (mul_pos (by norm_num) L)).mpr
    nlinarith only [sq_nonneg (l*r-eps*d)]
  have Q:actualRegularizedAffineEnvelopeDefect H P F G eps l u v=
      regularizedPhysicalAffinePrimal H P F eps l v-regularizedPhysicalAffinePrimal H P F eps l u+
        eps*inner ℝ (G-F) (periodicHeightOperator H P (v-u)):=by
    unfold actualRegularizedAffineEnvelopeDefect regularizedPhysicalAffinePrimal physicalUnnormalizedAffineEntropy
    simp only [map_sub,inner_sub_right,inner_sub_left]
    ring
  rw [Q]
  exact D.trans (by linarith only [A,K1])

theorem actual_regularized_affine_envelope_remainder {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F G : DiskGradientL2) {eps l : ℝ}
    (E : 0<eps) (L : 0<l) (u v : periodicPhysicalClosure H P)
    (U : ∀w,regularizedPhysicalAffinePrimal H P F eps l u≤regularizedPhysicalAffinePrimal H P F eps l w)
    (V : ∀w,regularizedPhysicalAffinePrimal H P G eps l v≤regularizedPhysicalAffinePrimal H P G eps l w):
    |actualRegularizedAffineEnvelopeDefect H P F G eps l u v|≤eps^2*‖G-F‖^2/(2*l) := by
  have A:=actual_regularized_affine_envelope_upper H P F G eps l u v V
  have B:=actual_regularized_affine_envelope_lower H P F G E L u v
    (actual_regularized_physical_primal_minimum_residual H P F eps l u U)
  rw [abs_of_nonpos A]
  rw [neg_div] at B
  linarith only [B]

#print axioms actual_regularized_affine_envelope_remainder
end AdS4CFT3.DiskQES.Angular
