import AdS4CFT3.DiskQESAngularWeakEnergyUnweightedRepresentatives
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightCorrection

/-!
# Physical distributional cubic Jacobi equation on the periodic disk

The unique completed periodic cubic correction has
reconstructed height and weighted local weak derivatives.
Dividing the actual gradient components by their weights
gives its actual unweighted derivatives on the interior.
Its weak Euler equation is a measured physical divergence
identity with the true nonlinear cubic current of the
leading graph, without replacing the physical operator
by a matrix of formal spectral labels.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def weakCubicRadialFlux (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ) :=
  radialWeight x.1*(weakUnweightedR u x-cubicWeakMultiplier h x*measuredGraphR h x)

def weakCubicAngularFlux (h : ℝ→ℝ→ℝ) (u : DiskEnergyHilbert) (x : ℝ×ℝ) :=
  angularWeight x.1*(weakUnweightedA u x-cubicWeakMultiplier h x*measuredGraphA h x)

theorem periodic_cubic_physical_weak_divergence {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    {B : ℝ} (B0 : 0≤B) (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    let u:=periodicCubicWeakCorrection H P B0 D
    Integrable (fun x=>weakCubicRadialFlux h u x*measuredGraphR g x+
      weakCubicAngularFlux h u x*measuredGraphA g x) diskMeasure ∧
      (∫x,weakCubicRadialFlux h u x*measuredGraphR g x+
        weakCubicAngularFlux h u x*measuredGraphA g x ∂diskMeasure)=0 := by
  dsimp only
  let u:=periodicCubicWeakCorrection H P B0 D
  have E:=periodic_cubic_weak_equation_on_closure H P B0 D (periodic_gradient_mem H P G Q)
  rw [cubic_energy_source_pair_exact H G B0 D,real_inner_comm] at E
  have L:=weak_unweighted_cross_actual_graph G u
  rw [←L] at E
  let K:=fullCross (measuredGraphR g) (measuredGraphA g) (weakUnweightedR u) (weakUnweightedA u)
  have I:Integrable K diskMeasure:=full_cross_integrable G.measuredR G.measuredA
    (weak_unweighted_radial_measurable u) (weak_unweighted_angular_measurable u) G.finiteQuad (weak_unweighted_quad_integrable u)
  have J:=cubic_weak_work_integrable H G B0 D
  have X:(fun x=>weakCubicRadialFlux h u x*measuredGraphR g x+
      weakCubicAngularFlux h u x*measuredGraphA g x)=fun x=>K x-cubicGraphWeakDensity h g x:=by
    funext x;unfold weakCubicRadialFlux weakCubicAngularFlux K cubicGraphWeakDensity
      cubicWeakMultiplier fullCross crossDensity;ring
  rw [X]
  refine ⟨I.sub J,?_⟩
  rw [integral_sub I J]
  exact sub_eq_zero.mpr E

#print axioms periodic_cubic_physical_weak_divergence
end AdS4CFT3.DiskQES.Angular
