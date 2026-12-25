import AdS4CFT3.DiskQESAngularStateResponseNormTrace
import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedback

/-!
# Genuine physical Lipschitz stability under state force variation
The actual bounded periodic Hilbert adjoint is linear, so
the difference of two supplied state-force corrections has
the true physical weighted pointwise bound controlled by
the L² norm of their difference. In particular varying the
bounded state Hessian changes the second weak QES response
by precisely the force of the operator difference; both
physical height and energy are controlled, rather than
merely the value of the formal entropy functional.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_height_force_sub {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F G : DiskGradientL2):
    periodicHeightForce H P (F-G)=periodicHeightForce H P F-periodicHeightForce H P G := by
  unfold periodicHeightForce
  rw [map_sub]

theorem actual_periodic_state_response_lipschitz {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F G : DiskGradientL2):
    let u:=periodicHeightForce H P F
    let v:=periodicHeightForce H P G
    ‖u-v‖≤‖F-G‖ ∧
    ∃h:ℝ×ℝ→ℝ,Measurable h ∧
      h=ᵐ[diskMeasure] (periodicHeightOperator H P u-periodicHeightOperator H P v:DiskGradientL2) ∧
      ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤stateResponseTraceConstant*‖F-G‖*t*sqrt t := by
  dsimp only
  have E:=periodic_height_force_energy_bound H P (F-G)
  rw [periodic_height_force_sub] at E
  refine ⟨E,?_⟩
  obtain ⟨h,M,Q,B⟩:=actual_periodic_state_height_norm_trace H P (F-G)
  rw [periodic_height_force_sub,map_sub] at Q
  exact ⟨h,M,Q,B⟩

theorem periodic_second_state_correction_difference {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian):
    periodicStateSecondCorrection H P K-periodicStateSecondCorrection H P L=
      periodicHeightForce H P ((L-K) (diskPhysicalHeightL2 H)) := by
  unfold periodicStateSecondCorrection
  change -(periodicHeightForce H P (K (periodicHeightOperator H P (periodicLeadingVector H P))))-
    -(periodicHeightForce H P (L (periodicHeightOperator H P (periodicLeadingVector H P))))=_
  rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H
    from periodic_height_operator_actual H P H P]
  change _=periodicHeightForce H P (L (diskPhysicalHeightL2 H)-K (diskPhysicalHeightL2 H))
  rw [periodic_height_force_sub]
  abel

theorem actual_periodic_second_state_hessian_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian):
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateSecondCorrection H P L
    let z:=diskPhysicalHeightL2 H
    ‖u-v‖≤‖K-L‖*‖z‖ ∧
      ∃h:ℝ×ℝ→ℝ,Measurable h ∧ h=ᵐ[diskMeasure] (periodicHeightOperator H P u-periodicHeightOperator H P v:DiskGradientL2) ∧
        ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤stateResponseTraceConstant*‖K-L‖*‖z‖*t*sqrt t := by
  dsimp only
  let z:=diskPhysicalHeightL2 H
  let F:=(L-K) z
  have B:‖F‖≤‖K-L‖*‖z‖:=by
    unfold F
    rw [norm_sub_rev K L]
    exact (L-K).le_opNorm z
  have D:=periodic_second_state_correction_difference H P K L
  have E:=periodic_height_force_energy_bound H P F
  rw [←D] at E
  refine ⟨E.trans B,?_⟩
  obtain ⟨h,M,Q,A⟩:=actual_periodic_state_height_norm_trace H P F
  change h=ᵐ[diskMeasure] (periodicHeightOperator H P (periodicHeightForce H P F):DiskGradientL2) at Q
  rw [←D,map_sub] at Q
  refine ⟨h,M,Q,?_⟩
  intro t T φ
  have X:=mul_le_mul_of_nonneg_left B state_response_trace_constant_nonneg
  exact (A t T φ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right X T.1) (sqrt_nonneg t) |>.trans_eq (by ring))

#print axioms actual_periodic_state_response_lipschitz
#print axioms actual_periodic_second_state_hessian_stability
end AdS4CFT3.DiskQES.Angular
