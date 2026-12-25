import AdS4CFT3.DiskQESAngularRadialGeneralFeedback
import AdS4CFT3.DiskQESAngularRadialAffineExactQESExistence

/-!
# General radial-sector representative of the actual state entropy gradient
The supplied state entropy is on the entire measured
physical disk L² height Hilbert space. Its restriction to
radial closed-chart heights may be furnished by an actual
radial source representative, possibly nonlocal. Small
L² response and Lipschitz assumptions concern that
representative only. A fixed-point radial surface then
satisfies the exact projected QES residual against every
periodic physical trial, because the supplied state
gradient at its canonical measured height is exactly the
frozen-source gradient. A convex supplied state entropy
implies global weak minimization and strict uniqueness.
No general QFT entropy or rotation symmetry is proved
from the formalism: the radial representative condition
is an explicit hypothesis on the actual supplied state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem radial_closed_height_disk_memLp (v : RadialClosedHeight):
    MemLp (fun x:ℝ×ℝ=>radialClosedHeightExtension v x.1) 2 diskMeasure := by
  have A:MemLp (radialClosedHeightExtension v) 2 RadialChartMeasure:=by
    simpa only [one_mul] using radial_closed_height_extension_scaled_L2 v 1
  exact A.comp_fst fullCircleVolume

def radialClosedHeightDiskL2 (v : RadialClosedHeight):DiskGradientL2 :=
  (radial_closed_height_disk_memLp v).toLp (fun x=>radialClosedHeightExtension v x.1)

theorem radial_general_feedback_actual_measured_height {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t):
    let T:=radial_general_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (F v.1)
    periodicHeightOperator H P (radialAffineExactWeakQES T)=radialClosedHeightDiskL2 v.1 := by
  dsimp only
  let T:=radial_general_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  have E:periodicHeightOperator H P (radialAffineExactWeakQES T)=diskPhysicalHeightL2 H:=
    periodic_height_operator_actual H P H P
  rw [E]
  apply Lp.ext
  filter_upwards [(physical_graph_height_memLp H).coeFn_toLp,(radial_closed_height_disk_memLp v.1).coeFn_toLp,
    ae_actual_depth] with x A B X
  change diskPhysicalHeightL2 H x=radialClosedHeightDiskL2 v.1 x
  change diskPhysicalHeightL2 H x=radialAffinePrimitive eps (F v.1) x.1 at A
  change radialClosedHeightDiskL2 v.1 x=radialClosedHeightExtension v.1 x.1 at B
  rw [A,B,V x.1 ⟨X.1.le,X.2.le⟩]

def ActualRadialStateRepresentative {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Ψ : DiskGradientL2→DiskGradientL2):Prop :=
  ∀v:RadialHeightBall,Ψ (radialClosedHeightDiskL2 v.1)=radialAffineDiskForce (radial_general_feedback_affine_source S v)

theorem actual_radial_general_state_exact_residual {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Ψ : DiskGradientL2→DiskGradientL2)
    (R : ActualRadialStateRepresentative S Ψ) (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t):
    let T:=radial_general_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (F v.1)
    let u:=radialAffineExactWeakQES T
    exactPeriodicQESResidual H P u (Ψ (periodicHeightOperator H P u)) eps=0 := by
  dsimp only
  rw [radial_general_feedback_actual_measured_height S v V,R v]
  exact actual_small_radial_affine_exact_residual (radial_general_feedback_affine_source S v) S.epsPos

theorem actual_radial_general_convex_state_exact_qes_exists {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Q : DiskGradientL2→ℝ)
    (Ψ : DiskGradientL2→DiskGradientL2) (R : ActualRadialStateRepresentative S Ψ)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (C : ConvexOn ℝ univ Q):
    ∃v:RadialHeightBall,
      let T:=radial_general_feedback_affine_source S v
      let H:=radial_affine_graph_physical T
      let P:=radial_affine_graph_periodic eps (F v.1)
      let u:=radialAffineExactWeakQES T
      exactPeriodicQESResidual H P u (Ψ (periodicHeightOperator H P u)) eps=0 ∧
      (∀w:periodicPhysicalClosure H P,
        exactPeriodicQESResidual H P w (Ψ (periodicHeightOperator H P w)) eps=0 → w=u) ∧
      (∀w:periodicPhysicalClosure H P,
        actualExactWeakGeneralizedEntropy H P Q u eps≤actualExactWeakGeneralizedEntropy H P Q w eps) := by
  obtain ⟨v,V⟩:=actual_radial_general_feedback_fixedpoint S
  refine ⟨v,?_⟩
  dsimp only
  let T:=radial_general_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  let u:=radialAffineExactWeakQES T
  have U:=actual_radial_general_state_exact_residual S Ψ R v V
  refine ⟨U,?_,?_⟩
  · intro w W
    exact exact_monotone_state_qes_unique H P Ψ
      (actual_convex_state_force_monotone Q C Ψ D) S.epsPos w u W U
  · exact actual_convex_state_exact_qes_global_minimum H P Q C Ψ D S.epsPos u U

#print axioms actual_radial_general_state_exact_residual
#print axioms actual_radial_general_convex_state_exact_qes_exists
end AdS4CFT3.DiskQES.Angular
