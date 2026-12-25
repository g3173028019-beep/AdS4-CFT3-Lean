import AdS4CFT3.DiskQESAngularRadialQuadraticFeedback
import AdS4CFT3.DiskQESAngularRadialQuadraticStateEntropy

/-!
# Actual exact QES under self-consistent positive quadratic state feedback
The closed-chart contraction produces a height for which
the state source equals F0+λ times the actual radial
height. Identify the measured state force in the physical
disk Hilbert space with this genuine non-affine entropy
derivative, using the actual graph/height reconstruction.
The radial exact nonlinear area solution consequently
satisfies the complete periodic projected QES residual
for this supplied state entropy, not just the frozen-source
equation or radial trial equation. Its convex state
entropy guarantees uniqueness and global minimum in the
entire physical periodic weak space.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialQuadraticStateEntropy {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):DiskGradientL2→ℝ :=
  physicalLocalQuadraticStateEntropy (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l

def radialQuadraticStateForce {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):DiskGradientL2→DiskGradientL2 :=
  physicalLocalQuadraticStateForce (radialAffineDiskForce (radial_quadratic_feedback_base_affine S)) l

theorem radial_quadratic_feedback_actual_measured_force {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t):
    let T:=radial_quadratic_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
    radialAffineDiskForce T=radialQuadraticStateForce S (periodicHeightOperator H P (radialAffineExactWeakQES T)) := by
  dsimp only
  let T:=radial_quadratic_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
  let A:=radialAffineDiskForce (radial_quadratic_feedback_base_affine S)
  have E:periodicHeightOperator H P (radialAffineExactWeakQES T)=diskPhysicalHeightL2 H:=
    periodic_height_operator_actual H P H P
  rw [E]
  change radialAffineDiskForce T=A+l • diskPhysicalHeightL2 H
  apply Lp.ext
  have M0:= (radial_affine_disk_source_memLp T).coeFn_toLp
  have M1:= (radial_affine_disk_source_memLp (radial_quadratic_feedback_base_affine S)).coeFn_toLp
  have M2:= (physical_graph_height_memLp H).coeFn_toLp
  filter_upwards [M0,M1,M2,Lp.coeFn_add A (l • diskPhysicalHeightL2 H),
    Lp.coeFn_smul l (diskPhysicalHeightL2 H),ae_actual_depth] with x B0 B1 B2 B3 B4 X
  change radialAffineDiskForce T x=(A+l • diskPhysicalHeightL2 H) x
  change radialAffineDiskForce T x=radialQuadraticSource F0 l v.1 x.1 at B0
  change A x=F0 x.1 at B1
  change diskPhysicalHeightL2 H x=radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) x.1 at B2
  change (A+l • diskPhysicalHeightL2 H) x=A x+(l • diskPhysicalHeightL2 H) x at B3
  change (l • diskPhysicalHeightL2 H) x=l*diskPhysicalHeightL2 H x at B4
  rw [B0,B3,B1,B4,B2,V x.1 ⟨X.1.le,X.2.le⟩]
  rfl

theorem actual_radial_quadratic_exact_qes_residual {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (radialQuadraticSource F0 l v.1) t=
        radialClosedHeightExtension v.1 t):
    let T:=radial_quadratic_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
    let u:=radialAffineExactWeakQES T
    exactPeriodicQESResidual H P u (radialQuadraticStateForce S (periodicHeightOperator H P u)) eps=0 := by
  dsimp only
  rw [←radial_quadratic_feedback_actual_measured_force S v V]
  exact actual_small_radial_affine_exact_residual (radial_quadratic_feedback_affine_source S v) S.epsPos

theorem actual_radial_quadratic_exact_qes_exists_global_minimum {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 l):
    ∃v:RadialHeightBall,
      let T:=radial_quadratic_feedback_affine_source S v
      let H:=radial_affine_graph_physical T
      let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
      let u:=radialAffineExactWeakQES T
      exactPeriodicQESResidual H P u (radialQuadraticStateForce S (periodicHeightOperator H P u)) eps=0 ∧
      (∀w:periodicPhysicalClosure H P,
        exactPeriodicQESResidual H P w (radialQuadraticStateForce S (periodicHeightOperator H P w)) eps=0 → w=u) ∧
      (∀w:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) u eps≤
          actualExactWeakGeneralizedEntropy H P (radialQuadraticStateEntropy S) w eps) := by
  obtain ⟨v,V⟩:=actual_radial_quadratic_feedback_fixedpoint S
  refine ⟨v,?_⟩
  dsimp only
  let T:=radial_quadratic_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
  let u:=radialAffineExactWeakQES T
  have U:=actual_radial_quadratic_exact_qes_residual S v V
  refine ⟨U,?_,?_⟩
  · intro w W
    exact exact_monotone_state_qes_unique H P (radialQuadraticStateForce S)
      (physical_local_quadratic_state_force_monotone _ S.lambdaNonneg) S.epsPos w u W U
  · exact actual_convex_state_exact_qes_global_minimum H P (radialQuadraticStateEntropy S)
      (physical_local_quadratic_state_entropy_convex _ S.lambdaNonneg)
      (radialQuadraticStateForce S) (physical_local_quadratic_state_directional_force _ _) S.epsPos u U

#print axioms radial_quadratic_feedback_actual_measured_force
#print axioms actual_radial_quadratic_exact_qes_residual
#print axioms actual_radial_quadratic_exact_qes_exists_global_minimum
end AdS4CFT3.DiskQES.Angular
