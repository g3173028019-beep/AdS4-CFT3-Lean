import AdS4CFT3.DiskQESAngularSignedStateSecondVariation
import AdS4CFT3.DiskQESAngularPhysicalNonzeroTrial

/-!
# Actual signed-state weak QES is a physical line-local minimum, but need not globally minimize
A genuine small-source fixed point of the signed quadratic
state feedback has exact first variation zero and positive
second variation along every nonzero complete periodic
physical direction. Thus each physical line through the
QES has a local minimum at the stationary surface. For
λ<0 the same global state model admits no finite lower
bound in that complete weak variational space. The
local result is linewise; no uniform neighborhood
minimum in the full H¹ topology is asserted.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_signed_radial_qes_line_local_minimum {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t):
    let T:=radial_general_feedback_affine_source (radial_signed_quadratic_response S) v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
    let u:=radialAffineExactWeakQES T
    ∀w:periodicPhysicalClosure H P,
      IsLocalMin (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (radialSignedQuadraticStateEntropy S)
        (u+c • w) eps) 0 := by
  dsimp only
  let T:=radial_general_feedback_affine_source (radial_signed_quadratic_response S) v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
  let u:=radialAffineExactWeakQES T
  intro w
  by_cases W:w=0
  · subst w
    simp only [smul_zero,add_zero]
    exact isLocalMin_const
  · have U:=actual_radial_general_state_exact_residual (radial_signed_quadratic_response S)
      (radialSignedQuadraticStateForce S) (radial_signed_quadratic_actual_representative S) v V
    have A:HasDerivAt (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (radialSignedQuadraticStateEntropy S)
      (u+c • w) eps) 0 0:= (actual_exact_qes_residual_iff_stationarity H P (radialSignedQuadraticStateEntropy S) u _
        (physical_local_quadratic_state_directional_force _ _ _) eps).mp U w
    have B:=actual_signed_quadratic_generalized_entropy_second_variation H P
      (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l eps u w
    have C:=actual_signed_small_radial_qes_positive_second_variation S v w W
    apply isLocalMin_of_deriv_deriv_pos _ A.deriv A.continuousAt
    change 0<deriv (fun c:ℝ=>deriv (fun d:ℝ=>actualExactWeakGeneralizedEntropy H P
      (physicalLocalQuadraticStateEntropy (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l)
      (u+d • w) eps) c) 0
    rw [B.deriv]
    exact C

theorem actual_negative_radial_qes_exists_local_lines_but_no_global_bound {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|) (L : l<0):
    let T:=radial_signed_quadratic_response S
    ∃v:RadialHeightBall,
      let A:=radial_general_feedback_affine_source T v
      let H:=radial_affine_graph_physical A
      let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
      let u:=radialAffineExactWeakQES A
      (∀w:periodicPhysicalClosure H P,IsLocalMin (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P
        (radialSignedQuadraticStateEntropy S) (u+c • w) eps) 0) ∧
      (¬∃m:ℝ,∀w:periodicPhysicalClosure H P,
        m≤actualExactWeakGeneralizedEntropy H P (radialSignedQuadraticStateEntropy S) w eps) := by
  dsimp only
  let T:=radial_signed_quadratic_response S
  obtain ⟨v,V⟩:=actual_radial_general_feedback_fixedpoint T
  refine ⟨v,actual_signed_radial_qes_line_local_minimum S v V,?_⟩
  exact actual_negative_quadratic_state_no_physical_global_minimum _ _
    (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) L eps

#print axioms actual_signed_radial_qes_line_local_minimum
#print axioms actual_negative_radial_qes_exists_local_lines_but_no_global_bound
end AdS4CFT3.DiskQES.Angular
