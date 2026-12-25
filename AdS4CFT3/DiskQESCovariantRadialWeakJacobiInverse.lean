import AdS4CFT3.DiskQESCovariantRadialWeakJacobiCoercivity
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Actual complete weak Lorentzian Jacobi response

The signed test formulation of the true coupled Jacobi
bilinear form at the small radial solution is coercive.
Lax-Milgram therefore provides an actual continuous
linear inverse in the complete original periodic weak
two-normal energy domain. The result applies to arbitrary
measured nonradial linearized forces, not only radial
modes or a finite Galerkin space; no claim of general
nonlinear nonradial existence is made.
-/
noncomputable section
open Real Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

-- Resolve the Hilbert structure once at the abstract physical closure,
-- instead of repeatedly unfolding the nonlinear solution and its proofs.
private def weakNormalHilbertInner {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) :
    InnerProductSpace ℝ (WeakNormalHilbert H P) := by
  unfold WeakNormalHilbert
  infer_instance

private theorem weakNormalHilbertComplete {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) :
    CompleteSpace (WeakNormalHilbert H P) := by
  unfold WeakNormalHilbert
  infer_instance

local instance {Fs Ft : RadialClosedHeight} (S : SmallActualCovariantRadialSolution Fs Ft) :
    InnerProductSpace ℝ (SmallRadialWeakNormal S) :=
  weakNormalHilbertInner S.finite_graphs.1 S.finite_graphs.2.2.1

local instance {Fs Ft : RadialClosedHeight} (S : SmallActualCovariantRadialSolution Fs Ft) :
    CompleteSpace (SmallRadialWeakNormal S) :=
  weakNormalHilbertComplete S.finite_graphs.1 S.finite_graphs.2.2.1

theorem SmallActualCovariantRadialSolution.signed_weak_jacobi_isCoercive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):IsCoercive S.signedWeakJacobi := by
  refine ⟨1/4,by norm_num,?_⟩
  intro u
  simpa only [pow_two,mul_assoc] using S.signed_weak_jacobi_coercive u

def SmallActualCovariantRadialSolution.weakJacobiOperator {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft):SmallRadialWeakNormal S≃L[ℝ] SmallRadialWeakNormal S :=
  S.signed_weak_jacobi_isCoercive.continuousLinearEquivOfBilin

theorem SmallActualCovariantRadialSolution.weak_jacobi_operator_inner {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (u v : SmallRadialWeakNormal S):
    inner ℝ (S.weakJacobiOperator u) v=S.signedWeakJacobi u v :=
  S.signed_weak_jacobi_isCoercive.continuousLinearEquivOfBilin_apply u v

def SmallActualCovariantRadialSolution.weakJacobiResponse {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F : SmallRadialWeakNormal S):SmallRadialWeakNormal S :=
  S.weakJacobiOperator.symm F

theorem SmallActualCovariantRadialSolution.weak_jacobi_response {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F v : SmallRadialWeakNormal S):
    S.signedWeakJacobi (S.weakJacobiResponse F) v=inner ℝ F v := by
  rw [←S.weak_jacobi_operator_inner]
  simp [SmallActualCovariantRadialSolution.weakJacobiResponse]

theorem SmallActualCovariantRadialSolution.weak_jacobi_response_unique {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F u : SmallRadialWeakNormal S)
    (E : ∀v,S.signedWeakJacobi u v=inner ℝ F v):
    u=S.weakJacobiResponse F := by
  apply S.weakJacobiOperator.injective
  change S.weakJacobiOperator u=S.weakJacobiOperator (S.weakJacobiOperator.symm F)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (S.signed_weak_jacobi_isCoercive.unique_continuousLinearEquivOfBilin (fun v=>(E v).symm)).symm

theorem SmallActualCovariantRadialSolution.weak_jacobi_energy_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F : SmallRadialWeakNormal S):
    ‖S.weakJacobiResponse F‖≤4*‖F‖ := by
  let u:=S.weakJacobiResponse F
  have C:=S.signed_weak_jacobi_coercive u
  have E:=S.weak_jacobi_response F u
  change S.signedWeakJacobi u u=inner ℝ F u at E
  rw [E] at C
  have I:=real_inner_le_norm F u
  change ‖u‖≤4*‖F‖
  by_contra! N
  have U:0<‖u‖:=lt_of_le_of_lt (by positivity) N
  nlinarith only [C,I,mul_pos (sub_pos.mpr N) U]

theorem SmallActualCovariantRadialSolution.weak_jacobi_response_difference_bound {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (F G : SmallRadialWeakNormal S):
    ‖S.weakJacobiResponse F-S.weakJacobiResponse G‖≤4*‖F-G‖ := by
  unfold SmallActualCovariantRadialSolution.weakJacobiResponse
  rw [←map_sub]
  exact S.weak_jacobi_energy_bound (F-G)

#print axioms SmallActualCovariantRadialSolution.weak_jacobi_response_unique
#print axioms SmallActualCovariantRadialSolution.weak_jacobi_energy_bound
end AdS4CFT3.DiskQES.Covariant
