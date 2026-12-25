import AdS4CFT3.DiskQESCovariantWeakNormalHeightPair

/-! # Continuous linear response to two measured physical state forces

Package the two original height-source perturbations as an
actual paired disk L² vector. The force representation is
linear, a contraction into the true weak energy pair,
and retains the physical temporal test sign. Composing
with the already verified true Jacobi inverse yields a
continuous linear response of norm at most four.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.signedStateForceLinear {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):DiskEnergyHilbert→ₗ[ℝ] SmallRadialWeakNormal S where
  toFun F:=S.signedJacobiStateForce (F 0) (F 1)
  map_add' F G:=by
    apply PiLp.ext
    intro i
    change (S.signedJacobiStateForce ((F+G) 0) ((F+G) 1)) i =
      (S.signedJacobiStateForce (F 0) (F 1)+S.signedJacobiStateForce (G 0) (G 1)) i
    rw [PiLp.add_apply,PiLp.add_apply,PiLp.add_apply]
    unfold SmallActualCovariantRadialSolution.signedJacobiStateForce
    change (if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 0+G 0) else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 1+G 1))=
      (if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 0) else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 1))+
      (if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (G 0) else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (G 1))
    by_cases I:i=0
    · simp only [I,if_true,periodicHeightForce,map_add,neg_add_rev];abel
    · simp only [I,if_false,periodicHeightForce,map_add]
  map_smul' c F:=by
    apply PiLp.ext
    intro i
    change (S.signedJacobiStateForce ((c • F) 0) ((c • F) 1)) i =
      (c • S.signedJacobiStateForce (F 0) (F 1)) i
    rw [PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply]
    unfold SmallActualCovariantRadialSolution.signedJacobiStateForce
    change (if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (c • F 0) else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (c • F 1))=
      c • (if i=0 then -periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 0) else periodicHeightForce S.finite_graphs.1 S.finite_graphs.2.2.1 (F 1))
    by_cases I:i=0
    · simp only [I,if_true,periodicHeightForce,map_smul,smul_neg]
    · simp only [I,if_false,periodicHeightForce,map_smul]

theorem SmallActualCovariantRadialSolution.signed_state_force_linear_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert):
    ‖S.signedStateForceLinear F‖≤‖F‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>DiskGradientL2) F,Fin.sum_univ_two]
  exact S.signed_jacobi_state_force_norm (F 0) (F 1)

def SmallActualCovariantRadialSolution.signedStateForceMap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):DiskEnergyHilbert→L[ℝ] SmallRadialWeakNormal S :=
  S.signedStateForceLinear.mkContinuous 1
    (fun F=>by simpa only [one_mul] using S.signed_state_force_linear_bound F)

def SmallActualCovariantRadialSolution.measuredStateResponseMap {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):DiskEnergyHilbert→L[ℝ] SmallRadialWeakNormal S :=
  S.weakJacobiOperator.symm.toContinuousLinearMap.comp S.signedStateForceMap

theorem SmallActualCovariantRadialSolution.measured_state_response_eq {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert):
    S.measuredStateResponseMap F=S.stateJacobiResponse (F 0) (F 1):=rfl

theorem SmallActualCovariantRadialSolution.measured_state_response_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F:DiskEnergyHilbert):
    ‖S.measuredStateResponseMap F‖≤4*‖F‖:=by
  have A:=S.state_jacobi_response_energy (F 0) (F 1)
  have N:‖F‖^2=‖F 0‖^2+‖F 1‖^2:=by rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rw [←S.measured_state_response_eq F,←N] at A
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [A]

theorem SmallActualCovariantRadialSolution.measured_state_response_difference {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G:DiskEnergyHilbert):
    ‖S.measuredStateResponseMap F-S.measuredStateResponseMap G‖≤4*‖F-G‖:=by
  rw [←map_sub]
  exact S.measured_state_response_bound (F-G)

#print axioms SmallActualCovariantRadialSolution.measured_state_response_bound
end AdS4CFT3.DiskQES.Covariant
