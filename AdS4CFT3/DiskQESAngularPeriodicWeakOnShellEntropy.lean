import AdS4CFT3.DiskQESAngularPeriodicLeadingEnergyClosure
import AdS4CFT3.DiskQESAngularWeakCorrectedExactArea

/-!
# Actual cubic on-shell entropy of the completed periodic affine disk response

For the true periodic geometric correction, the leading
complete weak equation cancels exactly the quadratic cross
energy and the affine force against the reconstructed third
order height. The completed gradients have honest measured
representatives, so the nonlinear integrated area expansion
is valid without postulating a smooth third-order graph.
Thus the renormalized shape entropy (with the previously
verified ordered physical approximants) has the genuine
negative geometric quartic cubic coefficient. This is the
affine-state sector; a general bulk entropy Hessian or
higher variation supplies extra state-dependent terms.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem weak_cubic_corrected_height_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (eps : ℝ):
    physicalClosureHeight H (weak_cubic_corrected_vector_mem H U eps)=
      eps • diskPhysicalHeightL2 H+eps^3 • physicalClosureHeight H U := by
  change physicalClosureHeight H
    (physicalGradientClosure.add_mem (physicalGradientClosure.smul_mem eps (disk_energy_vector_mem_closure H))
      (physicalGradientClosure.smul_mem (eps^3) U))=_
  have V:=disk_energy_vector_mem_closure H
  rw [physical_closure_height_add H (physicalGradientClosure.smul_mem eps V) (physicalGradientClosure.smul_mem (eps^3) U),
    physical_closure_height_scale H V eps,physical_closure_height_scale H U (eps^3),actual_physical_closure_height_on_vector H H]

theorem weak_cubic_corrected_entropy_exact (F : DiskGradientL2) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (eps : ℝ):
    weakAffineShapeEntropy F (physicalClosureHeight H (weak_cubic_corrected_vector_mem H U eps))
      (weakCubicCorrectedVector H u eps) eps=
    correctedShapeEntropy (measuredGraphR h) (measuredGraphA h) (weakUnweightedR u) (weakUnweightedA u)
      (inner ℝ F (diskPhysicalHeightL2 H)) (inner ℝ F (physicalClosureHeight H U)) eps := by
  unfold weakAffineShapeEntropy correctedShapeEntropy
  rw [weak_corrected_area_exact H,weak_cubic_corrected_height_exact H U,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem actual_periodic_weak_on_shell_affine_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure (infinite_closed_graph_physical D.smooth α O)
      (infinite_closed_graph_circle_periodic n α j)):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let V:=periodic_gradient_closure_le H (infinite_closed_graph_circle_periodic n α j) U
    let F:=infiniteForceL2 D.smooth α
    Tendsto (fun eps:ℝ=>(weakAffineShapeEntropy F
      (physicalClosureHeight H (weak_cubic_corrected_vector_mem H V eps))
      (weakCubicCorrectedVector H u eps) eps+eps*graphQuadValue h)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have V:=periodic_gradient_closure_le H P U
  let F:=infiniteForceL2 D.smooth α
  have E:=infinite_periodic_leading_weak_on_closure D α O U
  dsimp only at E
  have W3:(∫x,fullCross (measuredGraphR h) (measuredGraphA h) (weakUnweightedR u) (weakUnweightedA u) x ∂diskMeasure)+
      inner ℝ F (physicalClosureHeight H V)=0:=by
    rw [weak_unweighted_cross_actual_graph H];exact E
  have W0:2*(∫x,fullQuad (measuredGraphR h) (measuredGraphA h) x ∂diskMeasure)+
      inner ℝ F (diskPhysicalHeightL2 H)=0:=by
    rw [infinite_actual_affine_L2_pair D.smooth α H]
    exact infinite_actual_self_work D.smooth α O
  have L:=actual_stationary_source_shape_entropy H.measuredR H.measuredA
    (weak_unweighted_radial_measurable u) (weak_unweighted_angular_measurable u)
    H.finiteQuad (weak_unweighted_quad_integrable u) (actual_infinite_quartic_integrable D α O)
    (inner ℝ F (diskPhysicalHeightL2 H)) (inner ℝ F (physicalClosureHeight H V)) W3 W0
  apply L.congr
  intro eps
  rw [←weak_cubic_corrected_entropy_exact F H V eps]
  rfl

#print axioms actual_periodic_weak_on_shell_affine_entropy
end AdS4CFT3.DiskQES.Angular
