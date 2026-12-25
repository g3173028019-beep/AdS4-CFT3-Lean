import AdS4CFT3.DiskQESAngularWeakHeightAngularDerivative
import AdS4CFT3.DiskQESAngularInfiniteCompleteWeakCubic

/-!
# The full infinite-source weak cubic QES height and gradient pair

The complete weak correction of the true infinite leading
shape has an actual canonical L² height class and a true
weighted gradient Hilbert vector. Both local derivatives
agree weakly with the reconstructed height. The pair has
unique energy-space gradient and actual physical graph
approximants converging in height and weighted energy, with
cubic variation identity against all physical tests. The
result is the complete weak third-order spatial QES
correction under common support-gap data, not a claim of
pointwise C² regularity or the all-orders quantum surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_weak_height_solution {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let B:=infinitePhysicalEnergySup a b c M
    ∃w:DiskGradientL2,∃u:DiskEnergyHilbert,u∈physicalGradientClosure ∧
      ‖w‖≤‖u‖ ∧ ‖u‖^2/2≤B^2*graphQuadValue h ∧
      (∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,inner ℝ u (diskEnergyVector G)=cubicGraphWeakWork h g) ∧
      (∀r s : ℝ,∀ψ v : ℝ×ℝ→ℝ,∀T : PhysicalRadialWeakTest r s ψ v,
        inner ℝ w (T.height_test.toLp (radialCompactTest r s v))+
          inner ℝ (u 0) (T.gradient_test.toLp (radialWeightedCompactTest r s ψ))=0) ∧
      (∀r s : ℝ,∀ψ v : ℝ×ℝ→ℝ,∀T : PhysicalAngularWeakTest r s ψ v,
        inner ℝ w (T.height_test.toLp (angularCompactTest r s v))+
          inner ℝ (u 1) (T.gradient_test.toLp (angularWeightedCompactTest r s ψ))=0) ∧
      ∃g:ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g},
        Tendsto (fun k=>diskPhysicalHeightL2 (g k).2) atTop (𝓝 w) ∧
        Tendsto (fun k=>diskEnergyVector (g k).2) atTop (𝓝 u) := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let u:=cubicCompleteWeakCorrection H B (fun x X=>actual_infinite_quad_uniform_bound D α X)
  have E:=actual_complete_weak_correction H B (fun x X=>actual_infinite_quad_uniform_bound D α X)
  have U:u∈physicalGradientClosure:=E.1
  let w:=physicalClosureHeight H U
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  refine ⟨w,u,U,physical_closure_height_norm_bound H U,E.2.1,E.2.2,?_,?_,g,physical_closure_height_actual_limit H U g L,L⟩
  · intro r s ψ v T;exact reconstructed_height_radial_weak_derivative H U T
  · intro r s ψ v T;exact reconstructed_height_angular_weak_derivative H U T

#print axioms actual_infinite_cubic_weak_height_solution
end AdS4CFT3.DiskQES.Angular
