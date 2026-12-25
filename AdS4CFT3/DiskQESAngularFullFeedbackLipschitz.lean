import AdS4CFT3.DiskQESAngularOnShellEntropyStability
import AdS4CFT3.DiskQESAngularPeriodicWeakStateOnShellEntropy

/-!
# Quantitative full perturbative QES shape difference
Both leading geometry and cubic geometric forcing are fixed.
The complete second- and third-order state input changes
combine into a single actual L² force for the true periodic
Jacobi adjoint. This yields an explicit physical weak
energy and measured UV bound at each nonnegative ε, not
only continuity of Taylor coefficients or each isolated
modal correction. The weighted height corresponds exactly
to the true measured difference of the two full shapes.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_feedback_difference_exact {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    (u v x y : periodicPhysicalClosure H P) (eps : ℝ):
    periodicFeedbackShape H P u v eps-periodicFeedbackShape H P x y eps=
      eps^2 • (u-x)+eps^3 • (v-y) := by
  unfold periodicFeedbackShape
  module

def fullStateFeedbackDifferenceBound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (K L : DiskStateHessian) (T U : DiskStateThirdForce) (eps : ℝ):ℝ :=
  eps^2*‖K-L‖*‖diskPhysicalHeightL2 H‖+eps^3*thirdStateDifferenceNormBound H K L T U

theorem actual_periodic_full_feedback_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h₀) (measuredGraphA h₀) x≤B)
    (K L : DiskStateHessian) (T U : DiskStateThirdForce) {eps : ℝ} (E : 0≤eps):
    let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D K T) eps
    let v:=periodicFeedbackShape H P (periodicStateSecondCorrection H P L) (periodicStateThirdCorrection H P B0 D L U) eps
    let C:=fullStateFeedbackDifferenceBound H K L T U eps
    ‖u-v‖≤C ∧
      ∃h:ℝ×ℝ→ℝ,Measurable h ∧ h=ᵐ[diskMeasure] (periodicHeightOperator H P u-periodicHeightOperator H P v:DiskGradientL2) ∧
        ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤stateResponseTraceConstant*C*t*sqrt t := by
  dsimp only
  let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D K T) eps
  let v:=periodicFeedbackShape H P (periodicStateSecondCorrection H P L) (periodicStateThirdCorrection H P B0 D L U) eps
  let f:=(L-K) (diskPhysicalHeightL2 H)
  let g:=thirdStateDifferenceForce H P K L T U
  let F:=eps^2 • f+eps^3 • g
  have D0:u-v=periodicHeightForce H P F:=by
    unfold u v
    rw [periodic_feedback_difference_exact,periodic_second_state_correction_difference,periodic_state_third_difference_exact]
    unfold F f g periodicHeightForce
    rw [map_add,map_smul,map_smul]
  have A:‖f‖≤‖K-L‖*‖diskPhysicalHeightL2 H‖:=by
    unfold f
    rw [norm_sub_rev K L]
    exact (L-K).le_opNorm _
  have X:‖F‖≤fullStateFeedbackDifferenceBound H K L T U eps:=by
    unfold F fullStateFeedbackDifferenceBound
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg eps),Real.norm_of_nonneg (pow_nonneg E 3)]
    exact (add_le_add (mul_le_mul_of_nonneg_left A (sq_nonneg eps))
      (mul_le_mul_of_nonneg_left (actual_third_state_difference_force_bound H P K L T U) (pow_nonneg E 3))).trans_eq (by ring)
  have Z:=periodic_height_force_energy_bound H P F
  refine ⟨by rw [D0];exact Z.trans X,?_⟩
  obtain ⟨h,M,Q,TB⟩:=actual_periodic_state_height_norm_trace H P F
  change h=ᵐ[diskMeasure] (periodicHeightOperator H P (periodicHeightForce H P F):DiskGradientL2) at Q
  rw [←D0,map_sub] at Q
  refine ⟨h,M,Q,?_⟩
  intro t S φ
  exact (TB t S φ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left X state_response_trace_constant_nonneg) S.1) (sqrt_nonneg t))

#print axioms actual_periodic_full_feedback_stability
end AdS4CFT3.DiskQES.Angular
