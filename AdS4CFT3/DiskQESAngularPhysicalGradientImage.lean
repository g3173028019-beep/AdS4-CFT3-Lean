import AdS4CFT3.DiskQESAngularCubicEnergyProjection
import Mathlib.Topology.Sequences

/-!
# Actual physical gradient approximants in the weak energy closure

The physical graph space is closed under true graph sum and
scale. The Hilbert realization preserves these operations,
so the span appearing in the complete weak correction is
already the range of actual physical graphs. In particular
every complete weak energy vector is an energy limit of
real physical admissible graph gradients; the result does
not silently replace them by arbitrary two-component
vector fields. Stronger pointwise regularity requires
additional physical estimates beyond this closure result.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_weighted_R_add {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    physicalWeightedR (sumPhysicalGraph h g)=ᵐ[diskMeasure]
      fun x=>physicalWeightedR h x+physicalWeightedR g x := by
  filter_upwards [ae_actual_depth] with x X
  unfold physicalWeightedR measuredGraphR
  rw [graph_radial_add H.jets G.jets X x.2];ring

theorem physical_weighted_A_add {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    physicalWeightedA (sumPhysicalGraph h g)=ᵐ[diskMeasure]
      fun x=>physicalWeightedA h x+physicalWeightedA g x := by
  filter_upwards [ae_actual_depth] with x X
  unfold physicalWeightedA measuredGraphA
  rw [graph_angular_add H.jets G.jets X x.2];ring

theorem physical_weighted_R_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    physicalWeightedR (scalePhysicalGraph c h)=ᵐ[diskMeasure] fun x=>c*physicalWeightedR h x := by
  filter_upwards [ae_actual_depth] with x X
  unfold physicalWeightedR measuredGraphR
  rw [graph_radial_scale c H.jets X x.2];ring

theorem physical_weighted_A_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    physicalWeightedA (scalePhysicalGraph c h)=ᵐ[diskMeasure] fun x=>c*physicalWeightedA h x := by
  filter_upwards [ae_actual_depth] with x X
  unfold physicalWeightedA measuredGraphA
  rw [graph_angular_scale c H.jets X x.2];ring

theorem actual_L2_add_from_ae {f g k : ℝ×ℝ→ℝ} (F : MemLp f 2 diskMeasure) (G : MemLp g 2 diskMeasure) (K : MemLp k 2 diskMeasure)
    (E : k=ᵐ[diskMeasure] fun x=>f x+g x):K.toLp k=F.toLp f+G.toLp g := by
  apply Lp.ext
  filter_upwards [F.coeFn_toLp,G.coeFn_toLp,K.coeFn_toLp,Lp.coeFn_add (F.toLp f) (G.toLp g),E] with x F0 G0 K0 A E0
  rw [K0,A,E0,Pi.add_apply,F0,G0]

theorem actual_L2_scale_from_ae {f k : ℝ×ℝ→ℝ} (F : MemLp f 2 diskMeasure) (K : MemLp k 2 diskMeasure)
    (c : ℝ) (E : k=ᵐ[diskMeasure] fun x=>c*f x):K.toLp k=c • F.toLp f := by
  apply Lp.ext
  filter_upwards [F.coeFn_toLp,K.coeFn_toLp,Lp.coeFn_smul c (F.toLp f),E] with x F0 K0 A E0
  rw [K0,A,E0,Pi.smul_apply,F0,smul_eq_mul]

theorem disk_energy_vector_add {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    diskEnergyVector (physical_graph_add H G)=diskEnergyVector H+diskEnergyVector G := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact actual_L2_add_from_ae (physical_weighted_R_memLp H) (physical_weighted_R_memLp G)
      (physical_weighted_R_memLp (physical_graph_add H G)) (physical_weighted_R_add H G)
  · exact actual_L2_add_from_ae (physical_weighted_A_memLp H) (physical_weighted_A_memLp G)
      (physical_weighted_A_memLp (physical_graph_add H G)) (physical_weighted_A_add H G)

theorem disk_energy_vector_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    diskEnergyVector (physical_graph_scale c H)=c • diskEnergyVector H := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact actual_L2_scale_from_ae (physical_weighted_R_memLp H) (physical_weighted_R_memLp (physical_graph_scale c H))
      c (physical_weighted_R_scale c H)
  · exact actual_L2_scale_from_ae (physical_weighted_A_memLp H) (physical_weighted_A_memLp (physical_graph_scale c H))
      c (physical_weighted_A_scale c H)

def physicalGradientImage (h : {h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h}) :=diskEnergyVector h.2

/-- The nonempty physical class suffices for the zero image. In applications
we have the actual leading physical QES response as the witness. -/
def physicalGradientSubmodule {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) : Submodule ℝ DiskEnergyHilbert where
  carrier:=Set.range physicalGradientImage
  add_mem' := by
    rintro _ _ ⟨h,rfl⟩ ⟨g,rfl⟩
    exact ⟨⟨sumPhysicalGraph h.1 g.1,physical_graph_add h.2 g.2⟩,disk_energy_vector_add h.2 g.2⟩
  zero_mem' := by
    refine ⟨⟨scalePhysicalGraph 0 h₀,physical_graph_scale 0 H⟩,?_⟩
    exact (disk_energy_vector_scale 0 H).trans (zero_smul ℝ (diskEnergyVector H))
  smul_mem' := by
    rintro c _ ⟨h,rfl⟩
    exact ⟨⟨scalePhysicalGraph c h.1,physical_graph_scale c h.2⟩,disk_energy_vector_scale c h.2⟩

theorem physical_gradient_span_is_actual_image {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀):
    Submodule.span ℝ (Set.range physicalGradientImage)=physicalGradientSubmodule H := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ E=>E)
  · intro v V;exact Submodule.subset_span (show v∈Set.range physicalGradientImage from V)

theorem physical_gradient_closure_has_actual_approximants {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {v : DiskEnergyHilbert} (V : v∈physicalGradientClosure):
    ∃g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h},
      Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v) := by
  change v∈(Submodule.span ℝ (Set.range physicalGradientImage)).topologicalClosure at V
  rw [physical_gradient_span_is_actual_image H] at V
  change v∈closure (Set.range physicalGradientImage) at V
  obtain ⟨u,A,L⟩:=mem_closure_iff_seq_limit.mp V
  choose g hg using A
  refine ⟨g,?_⟩
  exact L.congr (fun n=>(hg n).symm)

#print axioms physical_gradient_closure_has_actual_approximants
end AdS4CFT3.DiskQES.Angular
