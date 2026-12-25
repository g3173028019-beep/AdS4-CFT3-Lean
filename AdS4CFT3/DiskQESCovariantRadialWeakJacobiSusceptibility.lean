import AdS4CFT3.DiskQESCovariantRadialWeakJacobiReciprocity

/-! # Definite pure-source susceptibility signs at the actual saddle

Although the original full Hessian is indefinite, the
sign-flipped diagonal has a strict physical energy bound.
For pure spatial forcing this forces the spatial response
work to be nonpositive; for pure temporal forcing the
temporal work is nonnegative, strictly so whenever the
actual energy response is nonzero. These are exact
linearized response stability signs, retaining mixed
normal couplings of the actual background.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem SmallActualCovariantRadialSolution.signed_state_jacobi_response_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):
    (1/4)*‖S.stateJacobiResponse F G‖^2≤
      -inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 ((S.stateJacobiResponse F G) 0))+
        inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 ((S.stateJacobiResponse F G) 1)) := by
  let u:=S.stateJacobiResponse F G
  have C:=S.signed_weak_jacobi_coercive u
  have E:=S.state_jacobi_response_equation F G u
  rw [←S.signed_weak_jacobi_integral] at E
  change (1/4)*‖u‖^2≤_
  change S.signedWeakJacobi u u + _ - _=0 at E
  linarith only [C,E]

theorem SmallActualCovariantRadialSolution.pure_spatial_jacobi_negative_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F : DiskGradientL2):
    S.stateJacobiWork F 0 (S.stateJacobiResponse F 0)≤ -(1/4)*‖S.stateJacobiResponse F 0‖^2 := by
  have E:=S.signed_state_jacobi_response_work F 0
  rw [inner_zero_left,add_zero] at E
  unfold SmallActualCovariantRadialSolution.stateJacobiWork
  rw [inner_zero_left,add_zero]
  linarith only [E]

theorem SmallActualCovariantRadialSolution.pure_temporal_jacobi_positive_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (G : DiskGradientL2):
    (1/4)*‖S.stateJacobiResponse 0 G‖^2≤S.stateJacobiWork 0 G (S.stateJacobiResponse 0 G) := by
  have E:=S.signed_state_jacobi_response_work 0 G
  rw [inner_zero_left,neg_zero,zero_add] at E
  unfold SmallActualCovariantRadialSolution.stateJacobiWork
  rwa [inner_zero_left,zero_add]

theorem SmallActualCovariantRadialSolution.pure_state_jacobi_strict_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):
    (S.stateJacobiResponse F 0≠0→S.stateJacobiWork F 0 (S.stateJacobiResponse F 0)<0) ∧
    (S.stateJacobiResponse 0 G≠0→0<S.stateJacobiWork 0 G (S.stateJacobiResponse 0 G)) := by
  constructor
  · intro E
    have P:=norm_pos_iff.mpr E
    have L:=S.pure_spatial_jacobi_negative_work F
    nlinarith only [L,sq_pos_of_pos P]
  · intro E
    have P:=norm_pos_iff.mpr E
    have L:=S.pure_temporal_jacobi_positive_work G
    nlinarith only [L,sq_pos_of_pos P]

#print axioms SmallActualCovariantRadialSolution.pure_state_jacobi_strict_work
end AdS4CFT3.DiskQES.Covariant
