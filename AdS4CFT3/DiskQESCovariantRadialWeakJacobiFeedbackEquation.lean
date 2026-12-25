import AdS4CFT3.DiskQESCovariantRadialWeakJacobiStateFeedback

/-! # Literal generalized-entropy Hessian equation with supplied feedback

The small bounded mixed state Hessian acts on both actual
reconstructed normal heights. A fixed point of the measured
state feedback map is exactly the solution of the original
unflipped physical area Hessian plus the supplied state
Hessian and source work against every complete periodic
weak test. Conversely any solution of this actual equation
is that fixed point. This is a true weak linearized QES
statement at a stationary background with supplied state
second derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.physical_jacobi_time_flip_pair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v:SmallRadialWeakNormal S):
    S.physicalJacobiPair u (weakNormalTimeFlip v)=S.signedWeakJacobi u v:=by
  unfold SmallActualCovariantRadialSolution.physicalJacobiPair
  rw [S.signed_weak_jacobi_integral]
  apply integral_congr_ae
  filter_upwards [S.jacobi_point_jet_time_flip v] with x X
  rw [X]

theorem SmallActualCovariantRadialSolution.physical_jacobi_state_equation_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G:DiskGradientL2) (u:SmallRadialWeakNormal S)
    (E:∀v,S.physicalJacobiPair u v+S.stateJacobiWork F G v=0):
    u=S.stateJacobiResponse F G := by
  apply S.state_jacobi_response_unique F G u
  intro v
  have J:=E (weakNormalTimeFlip v)
  rw [S.physical_jacobi_time_flip_pair] at J
  unfold SmallActualCovariantRadialSolution.stateJacobiWork at J
  rw [weak_normal_time_flip_zero,weak_normal_time_flip_one,map_neg,inner_neg_right,
    S.signed_weak_jacobi_integral] at J
  linarith only [J]

theorem SmallActualCovariantRadialSolution.paired_state_height_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert) (v:SmallRadialWeakNormal S):
    inner ℝ F (S.normalHeightPair v)=S.stateJacobiWork (F 0) (F 1) v:=by
  unfold SmallActualCovariantRadialSolution.stateJacobiWork
  rw [PiLp.inner_apply,Fin.sum_univ_two,S.normal_height_pair_component,S.normal_height_pair_component]

theorem SmallActualCovariantRadialSolution.measured_state_response_physical_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert) (v:SmallRadialWeakNormal S):
    S.physicalJacobiPair (S.measuredStateResponseMap F) v+inner ℝ F (S.normalHeightPair v)=0:=by
  rw [S.measured_state_response_eq,S.paired_state_height_work,S.state_jacobi_physical_work]
  exact neg_add_cancel _

theorem SmallActualCovariantRadialSolution.measured_state_response_physical_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S)
    (E:∀v,S.physicalJacobiPair u v+inner ℝ F (S.normalHeightPair v)=0):
    u=S.measuredStateResponseMap F:=by
  rw [S.measured_state_response_eq]
  apply S.physical_jacobi_state_equation_unique
  intro v
  simpa only [S.paired_state_height_work] using E v

def SmallActualCovariantRadialSolution.generalizedJacobiPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (u v:SmallRadialWeakNormal S):ℝ :=
  S.physicalJacobiPair u v+inner ℝ (K (S.normalHeightPair u)) (S.normalHeightPair v)

theorem SmallActualCovariantRadialSolution.feedback_physical_equation_iff {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S):
    S.stateFeedbackMap K F u=u↔∀v,S.generalizedJacobiPair K u v+inner ℝ F (S.normalHeightPair v)=0 := by
  constructor
  · intro U v
    have E:=S.measured_state_response_physical_equation (F+K (S.normalHeightPair u)) v
    change S.physicalJacobiPair (S.stateFeedbackMap K F u) v+
      inner ℝ (F+K (S.normalHeightPair u)) (S.normalHeightPair v)=0 at E
    rw [U,inner_add_left] at E
    unfold SmallActualCovariantRadialSolution.generalizedJacobiPair
    linarith only [E]
  · intro E
    have Q:S.measuredStateResponseMap (F+K (S.normalHeightPair u))=u:=by
      symm
      apply S.measured_state_response_physical_unique
      intro v
      have J:=E v
      unfold SmallActualCovariantRadialSolution.generalizedJacobiPair at J
      rw [inner_add_left]
      linarith only [J]
    exact Q

theorem SmallActualCovariantRadialSolution.generalized_jacobi_feedback_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F:DiskEnergyHilbert):
    ∃!u:SmallRadialWeakNormal S,∀v,S.generalizedJacobiPair K u v+inner ℝ F (S.normalHeightPair v)=0:=by
  simpa only [S.feedback_physical_equation_iff] using S.state_feedback_has_unique K B F

theorem SmallActualCovariantRadialSolution.generalized_jacobi_feedback_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F:DiskEnergyHilbert) (u:SmallRadialWeakNormal S)
    (E:∀v,S.generalizedJacobiPair K u v+inner ℝ F (S.normalHeightPair v)=0):
    ‖u‖≤8*‖F‖ :=
  S.state_feedback_energy_bound K B F u ((S.feedback_physical_equation_iff K F u).mpr E)

#print axioms SmallActualCovariantRadialSolution.generalized_jacobi_feedback_unique
end AdS4CFT3.DiskQES.Covariant
