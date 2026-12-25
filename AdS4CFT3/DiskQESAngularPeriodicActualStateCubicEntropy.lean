import AdS4CFT3.DiskQESAngularPeriodicWeakStateOnShellEntropy
import AdS4CFT3.DiskQESAngularWeakStateTaylorRemainder

/-!
# Actual state-dependent cubic feedback entropy with a controlled Taylor remainder

For a state whose actual renormalized height entropy
functional admits the supplied L² Taylor model and
uniform cubic little-o remainder, the canonical periodic
weak feedback shape has exactly the previously derived
shape entropy coefficients. A genuine state may differ
from its polynomial model at all finite couplings; the
controlled actual remainder does not change the third
coefficient. This is conditional on explicit regularity of
that actual state, not on a claim about arbitrary QFT
entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def periodicActualWeakStateEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (S : DiskGradientL2→ℝ) (u : periodicPhysicalClosure H P) (eps : ℝ) :=
  weakPhysicalAreaDefect u.1/eps+S (periodicHeightOperator H P u)-S 0

theorem actual_periodic_state_feedback_entropy_with_remainder {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (K : DiskStateHessian) (T : DiskStateThirdForce) (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y))
    (E : DiskGradientL2→ℝ) (R : StateThirdTaylorRemainder E (infiniteForceL2 D.smooth α) K T):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
    let z:=diskPhysicalHeightL2 H
    Tendsto (fun eps:ℝ=>(periodicActualWeakStateEntropy H P E (periodicFeedbackShape H P u v eps) eps+
      eps*graphQuadValue h-eps^2*inner ℝ (K z) z/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(‖u‖^2/2+graphQuarticValue h)+inner ℝ (T z z) z/6)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
  let F:=infiniteForceL2 D.smooth α
  let z:=diskPhysicalHeightL2 H
  let k:=periodicHeightOperator H P u
  let l:=periodicHeightOperator H P v
  have A:=actual_periodic_weak_state_feedback_entropy D α O K T S
  have L:=weak_feedback_actual_state_remainder_limit R z k l
  have Z:=A.add L
  rw [add_zero] at Z
  apply Z.congr
  intro eps
  unfold periodicActualWeakStateEntropy periodicWeakStateShapeEntropy
  rw [periodic_feedback_shape_height]
  ring

#print axioms actual_periodic_state_feedback_entropy_with_remainder
end AdS4CFT3.DiskQES.Angular
