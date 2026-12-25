import AdS4CFT3.DiskQESCovariantRadialWeakJacobiUnflipped

/-! # Reciprocity of genuine coupled normal state response

The signed coercive operator is not symmetric in general.
It is the physical unflipped second variation, however,
that is symmetric exactly. Pairing two actual full weak
measured-source solutions against each other therefore gives
the original mixed state susceptibility reciprocity,
including the nonzero background temporal slope. No
time-reflection or radial restriction is imposed on either
source perturbation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.stateJacobiWork {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (u : SmallRadialWeakNormal S):ℝ :=
  inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (u 0))+
    inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (u 1))

def SmallActualCovariantRadialSolution.physicalJacobiPair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):ℝ :=
  ∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x) (S.jacobiPointJet v x) ∂diskMeasure

theorem SmallActualCovariantRadialSolution.physical_jacobi_pair_symmetric {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):
    S.physicalJacobiPair u v=S.physicalJacobiPair v u := by
  unfold SmallActualCovariantRadialSolution.physicalJacobiPair
  apply integral_congr_ae
  exact ae_of_all _ fun x=>radial_scaled_hessian_symmetric _ _ _ _ _ _

theorem SmallActualCovariantRadialSolution.state_jacobi_physical_work {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (u : SmallRadialWeakNormal S):
    S.physicalJacobiPair (S.stateJacobiResponse F G) u= -S.stateJacobiWork F G u := by
  have E:=S.unflipped_state_jacobi_equation F G u
  unfold SmallActualCovariantRadialSolution.physicalJacobiPair SmallActualCovariantRadialSolution.stateJacobiWork
  linarith only [E]

theorem SmallActualCovariantRadialSolution.state_jacobi_reciprocity {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F₁ G₁ F₂ G₂ : DiskGradientL2):
    S.stateJacobiWork F₁ G₁ (S.stateJacobiResponse F₂ G₂)=
      S.stateJacobiWork F₂ G₂ (S.stateJacobiResponse F₁ G₁) := by
  have A:=S.state_jacobi_physical_work F₁ G₁ (S.stateJacobiResponse F₂ G₂)
  have B:=S.state_jacobi_physical_work F₂ G₂ (S.stateJacobiResponse F₁ G₁)
  rw [S.physical_jacobi_pair_symmetric] at A
  linarith only [A,B]

#print axioms SmallActualCovariantRadialSolution.state_jacobi_reciprocity
end AdS4CFT3.DiskQES.Covariant
