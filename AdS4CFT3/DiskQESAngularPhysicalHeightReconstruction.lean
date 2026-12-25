import AdS4CFT3.DiskQESAngularPhysicalRadialHardy
import AdS4CFT3.DiskQESAngularPhysicalGradientImage

/-!
# Canonical actual L² height for the complete physical energy closure

The physical radial Hardy bound proves that the measured
height classes of actual physical graphs are Lipschitz in
their genuine weighted gradient Hilbert norm. Therefore a
convergent physical energy approximating sequence has a
convergent height L² sequence. The limit is independent of
the approximants and supplies a canonical actual height
class for every element of the closed physical energy
space, including the full weak cubic correction. Pointwise
smoothness and strong boundary asymptotics are still
separate requirements, not conclusions of L² reconstruction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def diskPhysicalHeightL2 {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) : DiskGradientL2:=
  (physical_graph_height_memLp H).toLp (measuredGraphHeight h)

theorem actual_physical_height_norm_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    ‖diskPhysicalHeightL2 H‖≤‖diskEnergyVector H‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,disk_energy_norm_exact]
  unfold diskPhysicalHeightL2
  rw [actual_L2_inner_real]
  simpa only [sq] using physical_graph_height_l2_jacobi_bound H

theorem physical_height_L2_add {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    diskPhysicalHeightL2 (physical_graph_add H G)=diskPhysicalHeightL2 H+diskPhysicalHeightL2 G :=
  actual_L2_add_from_ae (physical_graph_height_memLp H) (physical_graph_height_memLp G)
    (physical_graph_height_memLp (physical_graph_add H G)) (ae_of_all _ fun x=>rfl)

theorem physical_height_L2_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    diskPhysicalHeightL2 (physical_graph_scale c H)=c • diskPhysicalHeightL2 H :=
  actual_L2_scale_from_ae (physical_graph_height_memLp H) (physical_graph_height_memLp (physical_graph_scale c H))
    c (ae_of_all _ fun x=>rfl)

theorem physical_height_energy_dist_bound {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    dist (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 G)≤dist (diskEnergyVector H) (diskEnergyVector G) := by
  have G0:=physical_graph_scale (-1) G
  have E:=actual_physical_height_norm_bound (physical_graph_add H G0)
  rw [physical_height_L2_add H G0,physical_height_L2_scale (-1) G,disk_energy_vector_add H G0,disk_energy_vector_scale (-1) G,
    neg_one_smul,neg_one_smul,←sub_eq_add_neg,←sub_eq_add_neg] at E
  simpa only [dist_eq_norm] using E

theorem physical_gradient_sequence_height_limit (g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h})
    {v : DiskEnergyHilbert} (L : Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v)):
    ∃u:DiskGradientL2,Tendsto (fun n=>diskPhysicalHeightL2 (g n).2) atTop (𝓝 u) := by
  have E:CauchySeq (fun n=>diskEnergyVector (g n).2):=L.cauchySeq
  have F:CauchySeq (fun n=>diskPhysicalHeightL2 (g n).2):=by
    rw [Metric.cauchySeq_iff] at E ⊢
    intro ε P
    obtain ⟨N,W⟩:=E ε P
    exact ⟨N,fun m M n N0=>(physical_height_energy_dist_bound (g m).2 (g n).2).trans_lt (W m M n N0)⟩
  exact cauchySeq_tendsto_of_complete F

theorem physical_height_limit_independent (g f : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h})
    {v : DiskEnergyHilbert} (L : Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v))
    (K : Tendsto (fun n=>diskEnergyVector (f n).2) atTop (𝓝 v))
    {u w : DiskGradientL2} (A : Tendsto (fun n=>diskPhysicalHeightL2 (g n).2) atTop (𝓝 u))
    (B : Tendsto (fun n=>diskPhysicalHeightL2 (f n).2) atTop (𝓝 w)):
    u=w := by
  have E:=L.dist K;rw [dist_self] at E
  have F:Tendsto (fun n=>dist (diskPhysicalHeightL2 (g n).2) (diskPhysicalHeightL2 (f n).2)) atTop (𝓝 0):=by
    exact squeeze_zero' (Eventually.of_forall fun _=>dist_nonneg)
      (Eventually.of_forall fun n=>physical_height_energy_dist_bound (g n).2 (f n).2) E
  have C:=A.dist B
  exact dist_eq_zero.mp (tendsto_nhds_unique C F)

theorem actual_physical_height_closure_exists {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {v : DiskEnergyHilbert} (V : v∈physicalGradientClosure):
    ∃u:DiskGradientL2,∃g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h},
      Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v) ∧
      Tendsto (fun n=>diskPhysicalHeightL2 (g n).2) atTop (𝓝 u) := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H V
  obtain ⟨u,A⟩:=physical_gradient_sequence_height_limit g L
  exact ⟨u,g,L,A⟩

def physicalClosureHeight {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) {v : DiskEnergyHilbert} (V : v∈physicalGradientClosure) : DiskGradientL2:=
  Classical.choose (actual_physical_height_closure_exists H V)

theorem physical_closure_height_actual_limit {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) {v : DiskEnergyHilbert}
    (V : v∈physicalGradientClosure) (g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h})
    (L : Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v)):
    Tendsto (fun n=>diskPhysicalHeightL2 (g n).2) atTop (𝓝 (physicalClosureHeight H V)) := by
  obtain ⟨u,A⟩:=physical_gradient_sequence_height_limit g L
  obtain ⟨f,K,B⟩:=Classical.choose_spec (actual_physical_height_closure_exists H V)
  have E:=physical_height_limit_independent g f L K A B
  change u=physicalClosureHeight H V at E
  rw [←E];exact A

theorem physical_closure_height_norm_bound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) {v : DiskEnergyHilbert}
    (V : v∈physicalGradientClosure):‖physicalClosureHeight H V‖≤‖v‖ := by
  obtain ⟨g,L,A⟩:=Classical.choose_spec (actual_physical_height_closure_exists H V)
  exact le_of_tendsto_of_tendsto A.norm L.norm (Eventually.of_forall fun n=>actual_physical_height_norm_bound (g n).2)

#print axioms physical_height_energy_dist_bound
#print axioms physical_closure_height_actual_limit
end AdS4CFT3.DiskQES.Angular
