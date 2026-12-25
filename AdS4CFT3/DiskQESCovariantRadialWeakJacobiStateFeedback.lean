import AdS4CFT3.DiskQESCovariantMeasuredStateJacobiMap
import Mathlib.Topology.MetricSpace.Contracting

/-! # Actual mixed-normal bounded state Hessian feedback

A prescribed state's second shape derivative can be
represented by a bounded operator on the two genuine
measured heights. If its operator norm is at most 1/8,
the exact physical weak Lorentzian Jacobi inverse and
height contraction give a strict 1/2 contraction.
This proves unique full-periodic coupled linearized
response including nonlocal/mixed quantum state feedback,
with the state Hessian explicitly supplied, not inferred
for arbitrary QFT states.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev CovariantMeasuredStateHessian := DiskEnergyHilbert→L[ℝ] DiskEnergyHilbert

def SmallActualCovariantRadialSolution.stateFeedbackMap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (F:DiskEnergyHilbert)
    (u:SmallRadialWeakNormal S):SmallRadialWeakNormal S :=
  S.measuredStateResponseMap (F+K (S.normalHeightPair u))

theorem SmallActualCovariantRadialSolution.state_feedback_linear_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (u:SmallRadialWeakNormal S):
    ‖S.measuredStateResponseMap (K (S.normalHeightPair u))‖≤4*‖K‖*‖u‖:=by
  calc
    _≤4*‖K (S.normalHeightPair u)‖:=S.measured_state_response_bound _
    _≤4*(‖K‖*‖S.normalHeightPair u‖):=mul_le_mul_of_nonneg_left (K.le_opNorm _) (by norm_num)
    _≤_:=by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.normal_height_pair_bound u) (by positivity)

theorem SmallActualCovariantRadialSolution.state_feedback_half_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (u:SmallRadialWeakNormal S):
    ‖S.measuredStateResponseMap (K (S.normalHeightPair u))‖≤(1/2)*‖u‖:=by
  apply (S.state_feedback_linear_bound K u).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [B]) (norm_nonneg _)

theorem SmallActualCovariantRadialSolution.state_feedback_difference {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (F:DiskEnergyHilbert) (u v:SmallRadialWeakNormal S):
    S.stateFeedbackMap K F u-S.stateFeedbackMap K F v=
      S.measuredStateResponseMap (K (S.normalHeightPair (u-v))) := by
  unfold SmallActualCovariantRadialSolution.stateFeedbackMap
  rw [←map_sub,add_sub_add_left_eq_sub,←map_sub,←map_sub]

theorem SmallActualCovariantRadialSolution.state_feedback_contracting {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F:DiskEnergyHilbert):ContractingWith (1/2:NNReal) (S.stateFeedbackMap K F):=by
  refine ⟨by norm_num,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (S.stateFeedbackMap K F u) (S.stateFeedbackMap K F v)≤(1/2)*dist u v
  rw [dist_eq_norm,dist_eq_norm,S.state_feedback_difference]
  exact S.state_feedback_half_bound K B (u-v)

private theorem weakNormalFeedbackComplete {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) :
    CompleteSpace (WeakNormalHilbert H P) := by
  unfold WeakNormalHilbert
  infer_instance

theorem SmallActualCovariantRadialSolution.state_feedback_has_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F:DiskEnergyHilbert):∃!u:SmallRadialWeakNormal S,S.stateFeedbackMap K F u=u:=by
  letI:=weakNormalFeedbackComplete S.finite_graphs.1 S.finite_graphs.2.2.1
  have C:=S.state_feedback_contracting K B F
  obtain ⟨u,U,_⟩:=C.exists_fixedPoint (0:SmallRadialWeakNormal S) (edist_ne_top _ _)
  refine ⟨u,U,?_⟩
  intro v V
  have D:=C.2.dist_le_mul v u
  change dist (S.stateFeedbackMap K F v) (S.stateFeedbackMap K F u)≤(1/2)*dist v u at D
  rw [V,show S.stateFeedbackMap K F u=u from U] at D
  exact dist_eq_zero.mp (by linarith only [D,dist_nonneg (x:=v) (y:=u)])

theorem SmallActualCovariantRadialSolution.state_feedback_energy_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S) (U:S.stateFeedbackMap K F u=u):
    ‖u‖≤8*‖F‖:=by
  unfold SmallActualCovariantRadialSolution.stateFeedbackMap at U
  rw [map_add] at U
  have E:‖u‖≤‖S.measuredStateResponseMap F‖+‖S.measuredStateResponseMap (K (S.normalHeightPair u))‖:=
    ((congrArg (fun w:SmallRadialWeakNormal S=>‖w‖) U).symm.le).trans
      (norm_add_le (S.measuredStateResponseMap F) (S.measuredStateResponseMap (K (S.normalHeightPair u))))
  linarith only [E,S.measured_state_response_bound F,S.state_feedback_half_bound K B u]

#print axioms SmallActualCovariantRadialSolution.state_feedback_has_unique
#print axioms SmallActualCovariantRadialSolution.state_feedback_energy_bound
end AdS4CFT3.DiskQES.Covariant
