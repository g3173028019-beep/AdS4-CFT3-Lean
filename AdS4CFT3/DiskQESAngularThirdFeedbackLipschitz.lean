import AdS4CFT3.DiskQESAngularStateResponseLipschitz
import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedbackBounds

/-!
# Third-order full physical state-feedback stability
At fixed genuine leading geometry the actual cubic
geometric response cancels in two state perturbations.
The remaining exact third-order difference is the genuine
periodic adjoint response to the Hessian feedback
difference and the third state Taylor force difference.
The real weighted physical height and weak energy then
obey one quantitative bound, preserving all feedback
rather than omitting the second-order readjustment.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def thirdStateDifferenceForce {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian) (T U : DiskStateThirdForce):DiskGradientL2 :=
  L (periodicHeightOperator H P (periodicStateSecondCorrection H P L))-
    K (periodicHeightOperator H P (periodicStateSecondCorrection H P K))+
    (1/2:ℝ) • ((U-T) (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H))

def thirdStateDifferenceNormBound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (K L : DiskStateHessian) (T U : DiskStateThirdForce):ℝ :=
  (‖K‖+‖L‖)*‖K-L‖*‖diskPhysicalHeightL2 H‖+
    ‖T-U‖*‖diskPhysicalHeightL2 H‖^2/2

theorem periodic_state_third_difference_exact {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h₀) (measuredGraphA h₀) x≤B)
    (K L : DiskStateHessian) (T U : DiskStateThirdForce):
    periodicStateThirdCorrection H P B0 D K T-periodicStateThirdCorrection H P B0 D L U=
      periodicHeightForce H P (thirdStateDifferenceForce H P K L T U) := by
  unfold periodicStateThirdCorrection thirdStateDifferenceForce
  let g:=periodicGeometricThirdCorrection H P B0 D
  let z:=diskPhysicalHeightL2 H
  let x:=periodicHeightOperator H P (periodicStateSecondCorrection H P K)
  let y:=periodicHeightOperator H P (periodicStateSecondCorrection H P L)
  change g-periodicHeightForce H P (K x)-(1/2:ℝ) • periodicHeightForce H P (T z z)-
    (g-periodicHeightForce H P (L y)-(1/2:ℝ) • periodicHeightForce H P (U z z))=
      periodicHeightForce H P (L y-K x+(1/2:ℝ) • (U z z-T z z))
  unfold periodicHeightForce
  rw [map_add,map_sub,map_smul,map_sub]
  module

theorem periodic_state_second_energy_height_bound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K : DiskStateHessian):
    ‖periodicStateSecondCorrection H P K‖≤‖K‖*‖diskPhysicalHeightL2 H‖ := by
  unfold periodicStateSecondCorrection
  rw [norm_neg]
  change ‖periodicHeightForce H P (K (periodicHeightOperator H P (periodicLeadingVector H P)))‖≤_
  rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H
    from periodic_height_operator_actual H P H P]
  exact (periodic_height_force_energy_bound H P _).trans (K.le_opNorm _)

theorem actual_third_state_difference_force_bound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian) (T U : DiskStateThirdForce):
    ‖thirdStateDifferenceForce H P K L T U‖≤thirdStateDifferenceNormBound H K L T U := by
  let z:=diskPhysicalHeightL2 H
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateSecondCorrection H P L
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  have S:‖x-y‖≤‖K-L‖*‖z‖:=by
    unfold x y
    rw [←map_sub]
    exact (periodic_height_operator_norm_bound H P (u-v)).trans (actual_periodic_second_state_hessian_stability H P K L).1
  have X:‖x‖≤‖K‖*‖z‖:=(periodic_height_operator_norm_bound H P u).trans (periodic_state_second_energy_height_bound H P K)
  have E:L y-K x=L (y-x)+(L-K) x:=by
    rw [map_sub]
    change L y-K x=L y-L x+(L x-K x)
    abel
  have A:‖L y-K x‖≤(‖K‖+‖L‖)*‖K-L‖*‖z‖:=by
    rw [E]
    have Y:‖L (y-x)‖≤‖L‖*(‖K-L‖*‖z‖):=by
      apply (L.le_opNorm _).trans
      rw [norm_sub_rev y x]
      exact mul_le_mul_of_nonneg_left S (norm_nonneg _)
    have Q:‖(L-K) x‖≤‖K-L‖*(‖K‖*‖z‖):=by
      apply ((L-K).le_opNorm _).trans
      rw [norm_sub_rev L K]
      exact mul_le_mul_of_nonneg_left X (norm_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add Y Q).trans_eq (by ring))
  have J:‖(1/2:ℝ) • ((U-T) z z)‖≤‖T-U‖*‖z‖^2/2:=by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    have B:=periodic_state_third_force_bound (U-T) z
    rw [norm_sub_rev U T] at B
    linarith only [B]
  change ‖L y-K x+(1/2:ℝ) • ((U-T) z z)‖≤_
  exact (norm_add_le _ _).trans (add_le_add A J)

theorem actual_periodic_third_state_feedback_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h₀) (measuredGraphA h₀) x≤B)
    (K L : DiskStateHessian) (T U : DiskStateThirdForce):
    let u:=periodicStateThirdCorrection H P B0 D K T
    let v:=periodicStateThirdCorrection H P B0 D L U
    let C:=thirdStateDifferenceNormBound H K L T U
    ‖u-v‖≤C ∧
      ∃h:ℝ×ℝ→ℝ,Measurable h ∧ h=ᵐ[diskMeasure] (periodicHeightOperator H P u-periodicHeightOperator H P v:DiskGradientL2) ∧
        ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤stateResponseTraceConstant*C*t*sqrt t := by
  dsimp only
  let F:=thirdStateDifferenceForce H P K L T U
  have D0:=periodic_state_third_difference_exact H P B0 D K L T U
  have A:=actual_third_state_difference_force_bound H P K L T U
  have E:=periodic_height_force_energy_bound H P F
  rw [←D0] at E
  refine ⟨E.trans A,?_⟩
  obtain ⟨h,M,Q,TB⟩:=actual_periodic_state_height_norm_trace H P F
  change h=ᵐ[diskMeasure] (periodicHeightOperator H P (periodicHeightForce H P F):DiskGradientL2) at Q
  rw [←D0,map_sub] at Q
  refine ⟨h,M,Q,?_⟩
  intro t R φ
  exact (TB t R φ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left A state_response_trace_constant_nonneg) R.1) (sqrt_nonneg t))

#print axioms actual_periodic_third_state_feedback_stability
end AdS4CFT3.DiskQES.Angular
