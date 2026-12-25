import AdS4CFT3.DiskQESCovariantRadialWeakJacobiInverse

/-! # Exact nonradial measured state-force linearized response

The physical affine state perturbations act on the actual
reconstructed spatial/temporal heights. The signed temporal
test flips its state-force contribution as well as the
area Hessian. The resulting genuine source vector, not
an arbitrary formal potential, has norm controlled by the
full L² source energy. The inverse solves the literal
coupled Hessian integral equation against every full
periodic weak physical two-normal test.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.signedJacobiStateForce {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):SmallRadialWeakNormal S :=
  WithLp.toLp 2 (fun i:Fin 2=>if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 F
    else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 G)

theorem SmallActualCovariantRadialSolution.signed_jacobi_state_force_components {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):
    S.signedJacobiStateForce F G 0= -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 F ∧
      S.signedJacobiStateForce F G 1=periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 G := by
  constructor <;> rfl

theorem SmallActualCovariantRadialSolution.signed_jacobi_state_force_pair {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (v : SmallRadialWeakNormal S):
    inner ℝ (S.signedJacobiStateForce F G) v =
      -inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 0))+
        inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 1)) := by
  obtain ⟨A,B⟩:=S.signed_jacobi_state_force_components F G
  rw [PiLp.inner_apply,Fin.sum_univ_two,A,B,inner_neg_left,periodic_height_force_pair,periodic_height_force_pair]

theorem SmallActualCovariantRadialSolution.signed_jacobi_state_force_norm {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):
    ‖S.signedJacobiStateForce F G‖^2≤‖F‖^2+‖G‖^2 := by
  obtain ⟨A,B⟩:=S.signed_jacobi_state_force_components F G
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,A,B,norm_neg]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (periodic_height_force_energy_bound S.finite_graphs.1 S.finite_graphs.2.2.1 F) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (periodic_height_force_energy_bound S.finite_graphs.1 S.finite_graphs.2.2.1 G) 2)

def SmallActualCovariantRadialSolution.stateJacobiResponse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):SmallRadialWeakNormal S :=
  S.weakJacobiResponse (S.signedJacobiStateForce F G)

theorem SmallActualCovariantRadialSolution.state_jacobi_response_equation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (v : SmallRadialWeakNormal S):
    (∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet (S.stateJacobiResponse F G) x)
       (scaledTimeFlip (S.jacobiPointJet v x)) ∂diskMeasure)+
      inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 0))-
        inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 1))=0 := by
  rw [←S.signed_weak_jacobi_integral,SmallActualCovariantRadialSolution.stateJacobiResponse,
    S.weak_jacobi_response]
  erw [S.signed_jacobi_state_force_pair F G v]
  ring

theorem SmallActualCovariantRadialSolution.state_jacobi_response_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2) (u : SmallRadialWeakNormal S)
    (E : ∀v,(∫x,radialScaledHessianPair x.1 (S.height x.1) (radialClosedHeightExtension S.spaceSlope x.1)
      (radialClosedHeightExtension S.timeSlope x.1) (S.jacobiPointJet u x)
       (scaledTimeFlip (S.jacobiPointJet v x)) ∂diskMeasure)+
      inner ℝ F (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 0))-
        inner ℝ G (periodicHeightOperator S.finite_graphs.1 S.finite_graphs.2.2.1 (v 1))=0):
    u=S.stateJacobiResponse F G := by
  apply S.weak_jacobi_response_unique (S.signedJacobiStateForce F G) u
  intro v
  have R:=E v
  rw [←S.signed_weak_jacobi_integral] at R
  erw [S.signed_jacobi_state_force_pair F G v]
  linarith only [R]

theorem SmallActualCovariantRadialSolution.state_jacobi_response_energy {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : DiskGradientL2):
    ‖S.stateJacobiResponse F G‖^2≤16*(‖F‖^2+‖G‖^2) := by
  have A:=pow_le_pow_left₀ (norm_nonneg _) (S.weak_jacobi_energy_bound (S.signedJacobiStateForce F G)) 2
  have B:=S.signed_jacobi_state_force_norm F G
  unfold SmallActualCovariantRadialSolution.stateJacobiResponse
  nlinarith only [A,B]

#print axioms SmallActualCovariantRadialSolution.state_jacobi_response_equation
#print axioms SmallActualCovariantRadialSolution.state_jacobi_response_unique
#print axioms SmallActualCovariantRadialSolution.state_jacobi_response_energy
end AdS4CFT3.DiskQES.Covariant
