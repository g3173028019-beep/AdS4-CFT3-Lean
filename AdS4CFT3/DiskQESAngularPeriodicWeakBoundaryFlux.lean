import AdS4CFT3.DiskQESAngularPhysicalWeakBoundaryFlux
import AdS4CFT3.DiskQESAngularPeriodicWeakHeightCorrection

/-!
# Genuine angular seam cancellation and full radial endpoint control

An actual physical 2π-periodic graph has periodic actual
angular derivative, because the shifted differentiable
height function is identical. Consequently the angular
linear Jacobi boundary work at 0 and 2π cancels exactly
for periodic physical tests. Together with the true rim
and axis radial work bounds this closes the boundary-term
side of the general periodic weak Jacobi integration by
parts for the genuine infinite linear response.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_graph_actual_angular_derivative {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (P : CirclePeriodicGraph h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):graphAngular h t (φ+2*π)=graphAngular h t φ := by
  have C:HasDerivAt (fun x:ℝ=>x+2*π) 1 φ:=(hasDerivAt_id' φ).add_const _
  have A:HasDerivAt (fun x=>h t (x+2*π)) (graphAngular h t (φ+2*π)) φ:=by
    simpa only [Function.comp_def,mul_one,graphAngular] using (H.q0 t T (φ+2*π)).hasDerivAt.comp φ C
  have E:(fun x=>h t (x+2*π))=h t:=funext (P t)
  rw [E] at A
  exact A.unique (H.q0 t T φ).hasDerivAt

theorem periodic_angular_boundary_work_zero {h g : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (P : CirclePeriodicGraph h)
    (G : CirclePeriodicGraph g) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    linearAngular h t (2*π)*g t (2*π)-linearAngular h t 0*g t 0=0 := by
  have E:=periodic_graph_actual_angular_derivative H P T 0
  have F:=G t 0
  rw [zero_add] at E F
  unfold linearAngular
  rw [E,F];ring

theorem actual_infinite_periodic_boundary_work {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    let h:=infiniteClosedGraph n α j
    (∀t∈Ioo (0:ℝ) 1,linearAngular h t (2*π)*g t (2*π)-linearAngular h t 0*g t 0=0) ∧
      Tendsto (radialWeakBoundaryWork h g) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (radialWeakBoundaryWork h g) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  exact ⟨fun t T=>periodic_angular_boundary_work_zero H.jets (infinite_closed_graph_circle_periodic n α j) Q T,
    physical_radial_boundary_work_zero B (fun x X=>actual_infinite_quad_uniform_bound D α X) G⟩

#print axioms actual_infinite_periodic_boundary_work
end AdS4CFT3.DiskQES.Angular
