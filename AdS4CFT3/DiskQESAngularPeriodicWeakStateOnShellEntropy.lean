import AdS4CFT3.DiskQESAngularWeakFeedbackExactArea
import AdS4CFT3.DiskQESAngularWeakStateBulkEntropy

/-!
# True cubic entropy coefficient of full periodic weak state feedback

For the actual physical infinite leading graph, a supplied
bounded symmetric state Hessian and bounded third height
force give second and third weak corrections on the full
periodic energy space. The improved nonlinear area limit
requires no quartic energy of the corrections. Full
leading Green stationarity cancels the affine cross terms;
second-order state stationarity gives precisely minus the
second Jacobi energy. The cubic entropy coefficient keeps
the actual nonradial quartic and supplied third state term.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def periodicFeedbackShape {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u v : periodicPhysicalClosure H P) (eps : ℝ):periodicPhysicalClosure H P :=
  eps • periodicLeadingVector H P+eps^2 • u+eps^3 • v

def periodicWeakStateShapeEntropy {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (u : periodicPhysicalClosure H P) (eps : ℝ) :=
  weakPhysicalAreaDefect u.1/eps+boundedStateTaylorEntropy F K T (periodicHeightOperator H P u)

theorem periodic_feedback_shape_height {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u v : periodicPhysicalClosure H P) (eps : ℝ):
    periodicHeightOperator H P (periodicFeedbackShape H P u v eps)=
      weakFeedbackHeight (diskPhysicalHeightL2 H) (periodicHeightOperator H P u) (periodicHeightOperator H P v) eps := by
  unfold periodicFeedbackShape weakFeedbackHeight
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rw [show periodicHeightOperator H P (periodicLeadingVector H P)=diskPhysicalHeightL2 H from periodic_height_operator_actual H P H P]

theorem actual_periodic_weak_state_feedback_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (K : DiskStateHessian) (T : DiskStateThirdForce) (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let F:=infiniteForceL2 D.smooth α
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
    let z:=diskPhysicalHeightL2 H
    Tendsto (fun eps:ℝ=>(periodicWeakStateShapeEntropy H P F K T (periodicFeedbackShape H P u v eps) eps+
      eps*graphQuadValue h-eps^2*inner ℝ (K z) z/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(‖u‖^2/2+graphQuarticValue h)+inner ℝ (T z z) z/6)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let F:=infiniteForceL2 D.smooth α
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
  let z:=diskPhysicalHeightL2 H
  let k:=periodicHeightOperator H P u
  let l:=periodicHeightOperator H P v
  have E:=actual_weak_feedback_area_coefficient H u.1 v.1 (actual_infinite_quartic_integrable D α O)
  have W:=bounded_state_feedback_bulk_cubic_coefficient F K T S z k l
  have W0:2*graphQuadValue h+inner ℝ F z=0:=by
    rw [infinite_actual_affine_L2_pair D.smooth α H]
    exact infinite_actual_self_work D.smooth α O
  have W1:inner ℝ (diskEnergyVector H) u.1+inner ℝ F k=0:=
    infinite_periodic_leading_weak_on_closure D α O u.2
  have W2:inner ℝ (diskEnergyVector H) v.1+inner ℝ F l=0:=
    infinite_periodic_leading_weak_on_closure D α O v.2
  have WK:‖u‖^2+inner ℝ (K z) k=0:=by
    have Q:=periodic_state_second_weak_equation H P K u
    rwa [real_inner_self_eq_norm_sq] at Q
  have L:‖u.1‖^2/2+inner ℝ (diskEnergyVector H) v.1-graphQuarticValue h+
      (inner ℝ F l+inner ℝ (K z) k+inner ℝ (T z z) z/6)=
      -(‖u‖^2/2+graphQuarticValue h)+inner ℝ (T z z) z/6:=by
    change ‖u‖^2/2+inner ℝ (diskEnergyVector H) v.1-graphQuarticValue h+_=_
    linarith only [W2,WK]
  have U:=((E.add W).mono_left (nhdsGT_le_nhdsNE (0:ℝ)))
  rw [L] at U
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with eps (Q:0<eps)
  unfold periodicWeakStateShapeEntropy
  rw [periodic_feedback_shape_height]
  change _=_
  have A:(periodicFeedbackShape H P u v eps).1=weakFeedbackVector H u.1 v.1 eps:=rfl
  rw [A]
  have Z0:inner ℝ F z= -2*graphQuadValue h:=by linarith only [W0]
  have Z1:inner ℝ F k= -inner ℝ (diskEnergyVector H) u.1:=by linarith only [W1]
  rw [Z0,Z1]
  field_simp [Q.ne'] <;>ring

#print axioms actual_periodic_weak_state_feedback_entropy
end AdS4CFT3.DiskQES.Angular
