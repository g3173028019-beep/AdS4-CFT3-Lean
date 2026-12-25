import AdS4CFT3.DiskQESCovariantRadialWeakJacobiFeedbackEquation

/-! # Generalized weak response reciprocity with mixed state Hessian

A supplied symmetric two-height Hessian preserves the
physical unflipped Jacobi symmetry. Its unique small-norm
feedback responses therefore have reciprocal original
state work, and the actual full energy response depends
Lipschitz continuously on arbitrary measured source pairs.
No radiality or angular truncation is imposed on the
sources or on the state Hessian operator.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.generalized_jacobi_feedback_symmetric {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (J:∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (u v:SmallRadialWeakNormal S):
    S.generalizedJacobiPair K u v=S.generalizedJacobiPair K v u:=by
  unfold SmallActualCovariantRadialSolution.generalizedJacobiPair
  rw [S.physical_jacobi_pair_symmetric u v,J,real_inner_comm (S.normalHeightPair u) (K (S.normalHeightPair v))]

theorem SmallActualCovariantRadialSolution.generalized_jacobi_feedback_reciprocity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (J:∀x y,inner ℝ (K x) y=inner ℝ x (K y))
    (F G:DiskEnergyHilbert) (u v:SmallRadialWeakNormal S)
    (U:∀w,S.generalizedJacobiPair K u w+inner ℝ F (S.normalHeightPair w)=0)
    (V:∀w,S.generalizedJacobiPair K v w+inner ℝ G (S.normalHeightPair w)=0):
    inner ℝ F (S.normalHeightPair v)=inner ℝ G (S.normalHeightPair u):=by
  have A:=U v
  have B:=V u
  rw [S.generalized_jacobi_feedback_symmetric K J u v] at A
  linarith only [A,B]

theorem SmallActualCovariantRadialSolution.state_feedback_source_sub {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian)
    (F G:DiskEnergyHilbert) (u v:SmallRadialWeakNormal S):
    S.stateFeedbackMap K (F-G) (u-v)=S.stateFeedbackMap K F u-S.stateFeedbackMap K G v:=by
  unfold SmallActualCovariantRadialSolution.stateFeedbackMap
  have E:F-G+K (S.normalHeightPair (u-v))=
      (F+K (S.normalHeightPair u))-(G+K (S.normalHeightPair v)):=by
    rw [map_sub,map_sub]
    abel
  rw [E,map_sub]

theorem SmallActualCovariantRadialSolution.generalized_jacobi_feedback_lipschitz {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (K:CovariantMeasuredStateHessian) (B:‖K‖≤1/8)
    (F G:DiskEnergyHilbert) (u v:SmallRadialWeakNormal S)
    (U:∀w,S.generalizedJacobiPair K u w+inner ℝ F (S.normalHeightPair w)=0)
    (V:∀w,S.generalizedJacobiPair K v w+inner ℝ G (S.normalHeightPair w)=0):
    ‖u-v‖≤8*‖F-G‖:=by
  have A: S.stateFeedbackMap K (F-G) (u-v)=u-v:=by
    rw [S.state_feedback_source_sub,(S.feedback_physical_equation_iff K F u).mpr U,
      (S.feedback_physical_equation_iff K G v).mpr V]
  exact S.state_feedback_energy_bound K B (F-G) (u-v) A

#print axioms SmallActualCovariantRadialSolution.generalized_jacobi_feedback_reciprocity
#print axioms SmallActualCovariantRadialSolution.generalized_jacobi_feedback_lipschitz
end AdS4CFT3.DiskQES.Covariant
