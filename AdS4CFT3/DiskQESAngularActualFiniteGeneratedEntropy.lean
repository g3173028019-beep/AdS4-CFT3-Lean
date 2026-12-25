import AdS4CFT3.DiskQESAngularFinitePhysicalEntropy

/-!
# Actual finite-superposition generated QES and finite physical entropy

A finite ordinary incoming harmonic superposition with genuine
compact-interior continuous radial entropy forces generates all
actual mixed cubic Fourier sources. Proper mode-specific Green
inversion gives the physical correcting graph with full measure
and uniform physical UV trace. Its true nonlinear geometric
Euler residual cancels through cubic order, and its corrected
renormalized physical-z entropy is the exact finite shape entropy
for every fixed positive semiclassical coupling. The affine
source is the actual entire incoming finite Fourier distribution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

theorem actual_finite_generated_entropy {s : Finset ι} (n : ι→ℕ) (j : ι→ℝ→ℝ)
    (N : ∀i∈s,2≤n i) (J : ∀i∈s,InteriorSource (j i)):
    ∃g:ℝ→ℝ→ℝ,
      PhysicalFiniteGraph g ∧
      Integrable (fun x=>finiteAffineForce s n j x*measuredGraphHeight (actualFiniteLeading s n j) x) diskMeasure ∧
      Integrable (fun x=>finiteAffineForce s n j x*measuredGraphHeight g x) diskMeasure ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE g t φ+cubicGraphEuler (actualFiniteLeading s n j) t φ=0) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,Tendsto (fun eps:ℝ=>
        (nonlinearGraphEuler (correctedGraph (actualFiniteLeading s n j) g eps) t φ-
          eps*jacobiPDE (actualFiniteLeading s n j) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto
        (finiteGraphPhysicalEntropy (finiteAffineForce s n j) (actualFiniteLeading s n j) g eps)
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+finiteGraphShapeEntropy (finiteAffineForce s n j) (actualFiniteLeading s n j) g eps))) := by
  have H:=actual_finite_leading_physical_graph s n j N J
  obtain ⟨g,G,E,R⟩:=actual_finite_generated_physical_QES s n j N J
  refine ⟨g,G,finite_affine_source_integrable s n j J H,finite_affine_source_integrable s n j J G,E,R,?_⟩
  intro eps P
  exact actual_finite_graph_physical_entropy (finiteAffineForce s n j) H G P

#print axioms actual_finite_generated_entropy
end AdS4CFT3.DiskQES.Angular
