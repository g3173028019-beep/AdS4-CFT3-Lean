import AdS4CFT3.DiskQESAngularInfiniteAllPeriodicWeakStationarity
import AdS4CFT3.DiskQESAngularWeakAffineEntropyLimit

/-!
# Leading Jacobi stationarity on the full periodic weak energy closure

The actual all-periodic-test Green identity passes to each
periodic energy vector by genuine strong gradient and
canonical height L² convergence of periodic physical graph
approximants. The measured infinite source is a true L²
class, so the limit of its actual affine work is its pairing
with the reconstructed height. Thus the leading Jacobi
response is stationary against the very completed periodic
space in which the cubic weak correction is solved. This
supplies the missing weak cross-term cancellation for
higher-order on-shell entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem infinite_periodic_leading_weak_on_closure {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure (infinite_closed_graph_physical D.smooth α O)
      (infinite_closed_graph_circle_periodic n α j)):
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    inner ℝ (diskEnergyVector H) u+
      inner ℝ (infiniteForceL2 D.smooth α) (physicalClosureHeight H (periodic_gradient_closure_le H P U))=0 := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have U0:=periodic_gradient_closure_le H P U
  obtain ⟨g,L,A⟩:=periodic_closure_actual_height_approximants H P U
  have E:Tendsto (fun _ : ℕ=>diskEnergyVector H) atTop (𝓝 (diskEnergyVector H)):=tendsto_const_nhds
  have F:Tendsto (fun _ : ℕ=>infiniteForceL2 D.smooth α) atTop (𝓝 (infiniteForceL2 D.smooth α)):=tendsto_const_nhds
  have B:=(E.inner (𝕜:=ℝ) L).add (F.inner (𝕜:=ℝ) A)
  have Z:Tendsto (fun k=>inner ℝ (diskEnergyVector H) (diskEnergyVector (g k).2.1)+
      inner ℝ (infiniteForceL2 D.smooth α) (diskPhysicalHeightL2 (g k).2.1)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro k
    rw [disk_energy_inner_exact,infinite_actual_affine_L2_pair D.smooth α]
    exact (infinite_actual_all_periodic_leading_weak D α O (g k).2.1 (g k).2.2).symm
  exact tendsto_nhds_unique B Z

theorem actual_physical_closure_height_on_vector {h₀ h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h₀) (H : PhysicalFiniteGraph h):
    physicalClosureHeight H0 (disk_energy_vector_mem_closure H)=diskPhysicalHeightL2 H := by
  let g:=fun _ : ℕ=>(⟨h,H⟩:{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g})
  have L:Tendsto (fun k=>diskEnergyVector (g k).2) atTop (𝓝 (diskEnergyVector H)):=tendsto_const_nhds
  have A:=physical_closure_height_actual_limit H0 (disk_energy_vector_mem_closure H) g L
  have B:Tendsto (fun k=>diskPhysicalHeightL2 (g k).2) atTop (𝓝 (diskPhysicalHeightL2 H)):=tendsto_const_nhds
  exact tendsto_nhds_unique A B

theorem physical_closure_height_add {h₀ : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h₀) {u v : DiskEnergyHilbert}
    (U : u∈physicalGradientClosure) (V : v∈physicalGradientClosure):
    physicalClosureHeight H0 (physicalGradientClosure.add_mem U V)=physicalClosureHeight H0 U+physicalClosureHeight H0 V := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H0 U
  obtain ⟨k,M⟩:=physical_gradient_closure_has_actual_approximants H0 V
  let f:=fun n : ℕ=>(⟨sumPhysicalGraph (g n).1 (k n).1,physical_graph_add (g n).2 (k n).2⟩:{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g})
  have A:Tendsto (fun n=>diskEnergyVector (f n).2) atTop (𝓝 (u+v)):=by
    apply (L.add M).congr
    intro n;exact (disk_energy_vector_add (g n).2 (k n).2).symm
  have E:=physical_closure_height_actual_limit H0 (physicalGradientClosure.add_mem U V) f A
  have B:Tendsto (fun n=>diskPhysicalHeightL2 (f n).2) atTop (𝓝 (physicalClosureHeight H0 U+physicalClosureHeight H0 V)):=by
    apply ((physical_closure_height_actual_limit H0 U g L).add (physical_closure_height_actual_limit H0 V k M)).congr
    intro n;exact (physical_height_L2_add (g n).2 (k n).2).symm
  exact tendsto_nhds_unique E B

theorem physical_closure_height_scale {h₀ : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈physicalGradientClosure) (c : ℝ):
    physicalClosureHeight H0 (physicalGradientClosure.smul_mem c U)=c • physicalClosureHeight H0 U := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H0 U
  let f:=fun n : ℕ=>(⟨scalePhysicalGraph c (g n).1,physical_graph_scale c (g n).2⟩:{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g})
  have A:Tendsto (fun n=>diskEnergyVector (f n).2) atTop (𝓝 (c • u)):=by
    apply (L.const_smul c).congr
    intro n;exact (disk_energy_vector_scale c (g n).2).symm
  have E:=physical_closure_height_actual_limit H0 (physicalGradientClosure.smul_mem c U) f A
  have B:Tendsto (fun n=>diskPhysicalHeightL2 (f n).2) atTop (𝓝 (c•physicalClosureHeight H0 U)):=by
    apply ((physical_closure_height_actual_limit H0 U g L).const_smul c).congr
    intro n;exact (physical_height_L2_scale c (g n).2).symm
  exact tendsto_nhds_unique E B

theorem infinite_periodic_jacobi_score_exact_gap {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure (infinite_closed_graph_physical D.smooth α O)
      (infinite_closed_graph_circle_periodic n α j)):
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let V:=periodic_gradient_closure_le H P U
    let F:=infiniteForceL2 D.smooth α
    let w:=diskEnergyVector H
    ‖w+u‖^2/2+inner ℝ F (physicalClosureHeight H (physicalGradientClosure.add_mem (disk_energy_vector_mem_closure H) V))=
      (‖w‖^2/2+inner ℝ F (diskPhysicalHeightL2 H))+‖u‖^2/2 := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have V:=periodic_gradient_closure_le H P U
  have E:=infinite_periodic_leading_weak_on_closure D α O U
  dsimp only at E
  rw [physical_closure_height_add H (disk_energy_vector_mem_closure H) V,actual_physical_closure_height_on_vector H H,
    inner_add_right,norm_add_sq_real]
  linarith only [E]

#print axioms infinite_periodic_leading_weak_on_closure
#print axioms infinite_periodic_jacobi_score_exact_gap
end AdS4CFT3.DiskQES.Angular
