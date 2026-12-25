import AdS4CFT3.DiskQESAngularRadialNonlocalStateEntropy
import AdS4CFT3.DiskQESAngularRadialGeneralStatePhysicalEntropy

/-!
# Exact QES with a true nonlocal rank-one physical state-entropy kernel
The actual positive separable state Hessian on full disk
height L² is γ P⊗P, with γ=λ/(2π), not a local mass
or an affine frozen source. For the given small-source
inequality the genuine nonlinear area surface satisfies
the full periodic projected QES equation; convex
entropy gives uniqueness and global weak minimization.
Its original physical z-cutoff entropy finite part
exists and is minimized in the corresponding trace
admissible complete periodic competitor class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_radial_nonlocal_exact_qes_exists {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):
    let T:=radial_nonlocal_source_small_response S
    ∃v:RadialHeightBall,
      let A:=radial_general_feedback_affine_source T v
      let H:=radial_affine_graph_physical A
      let Q:=radial_affine_graph_periodic eps (radialNonlocalSource F0 P l v.1)
      let u:=radialAffineExactWeakQES A
      exactPeriodicQESResidual H Q u (radialNonlocalStateForce S (periodicHeightOperator H Q u)) eps=0 ∧
      (∀w:periodicPhysicalClosure H Q,
        exactPeriodicQESResidual H Q w (radialNonlocalStateForce S (periodicHeightOperator H Q w)) eps=0 → w=u) ∧
      (∀w:periodicPhysicalClosure H Q,
        actualExactWeakGeneralizedEntropy H Q (radialNonlocalStateEntropy S) u eps≤
          actualExactWeakGeneralizedEntropy H Q (radialNonlocalStateEntropy S) w eps) :=
  actual_radial_general_convex_state_exact_qes_exists (radial_nonlocal_source_small_response S)
    (radialNonlocalStateEntropy S) (radialNonlocalStateForce S)
    (radial_nonlocal_state_actual_representative S) (radial_nonlocal_state_directional_force S)
    (radial_nonlocal_state_entropy_convex S)

theorem actual_radial_nonlocal_exact_qes_physical_cutoff {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):
    let T:=radial_nonlocal_source_small_response S
    ∃v:RadialHeightBall,
      let A:=radial_general_feedback_affine_source T v
      let H:=radial_affine_graph_physical A
      let Q:=radial_affine_graph_periodic eps (radialNonlocalSource F0 P l v.1)
      let u:=radialAffineExactWeakQES A
      let a:=-2*π/eps+actualExactWeakGeneralizedEntropy H Q (radialNonlocalStateEntropy S) u eps
      (∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialNonlocalSource F0 P l v.1) t=
        radialClosedHeightExtension v.1 t) ∧
      Tendsto (radialGeneralExactPhysicalRegulatedEntropy T (radialNonlocalStateEntropy S) v)
        (𝓝[>] (0:ℝ)) (𝓝 a) := by
  dsimp only
  let T:=radial_nonlocal_source_small_response S
  obtain ⟨v,V⟩:=actual_radial_general_feedback_fixedpoint T
  exact ⟨v,V,actual_radial_general_exact_physical_entropy_limit T (radialNonlocalStateEntropy S) v⟩

#print axioms actual_radial_nonlocal_exact_qes_exists
#print axioms actual_radial_nonlocal_exact_qes_physical_cutoff
end AdS4CFT3.DiskQES.Angular
