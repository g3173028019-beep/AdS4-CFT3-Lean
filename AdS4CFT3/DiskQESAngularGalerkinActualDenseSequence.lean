import AdS4CFT3.DiskQESAngularGalerkinDensePhysicalLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# A countable dense nested Galerkin family of actual physical periodic graph vectors
The physical disk measure is finite on a countably
generated Borel chart, so its actual measured L² spaces
are second countable. The physical two-component Hilbert
space and its closed periodic subspace inherit this
property. The actual physical graph gradient image is
dense by the very definition and proven approximation
property of that closure. Taking a countable dense
sequence in the actual graph image gives genuine nested
finite-dimensional spans of actual physical graph
vectors with dense union. This removes an abstract
density premise in the Galerkin limiting theorem, but
does not by itself prove a uniform scaled-slope bound
for the corresponding exact solutions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

abbrev ActualPeriodicPhysicalGraph := {g:ℝ→ℝ→ℝ // PhysicalFiniteGraph g ∧ CirclePeriodicGraph g}

def actualPeriodicGraphVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (g : ActualPeriodicPhysicalGraph):periodicPhysicalClosure H P :=
  ⟨diskEnergyVector g.2.1,periodic_gradient_mem H P g.2.1 g.2.2⟩

theorem actual_periodic_graph_vector_dense_range {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    DenseRange (actualPeriodicGraphVector H P) := by
  intro u
  obtain ⟨g,G⟩:=periodic_closure_actual_approximants H P u.2
  have L:Tendsto (fun n=>actualPeriodicGraphVector H P (g n)) atTop (𝓝 u):=by
    exact tendsto_subtype_rng.mpr G
  exact mem_closure_of_tendsto L (Eventually.of_forall fun n=>mem_range_self (g n))

theorem actual_periodic_graph_dense_sequence {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    ∃g:ℕ→ActualPeriodicPhysicalGraph,DenseRange (fun n=>actualPeriodicGraphVector H P (g n)) := by
  let A:=range (actualPeriodicGraphVector H P)
  haveI : Nonempty A:=⟨⟨actualPeriodicGraphVector H P ⟨h,H,P⟩,mem_range_self _⟩⟩
  letI : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞)≠∞):=⟨by norm_num⟩
  letI : IsSeparable diskMeasure:=inferInstance
  letI : SecondCountableTopology DiskGradientL2:=inferInstance
  letI : SecondCountableTopology DiskEnergyHilbert:=inferInstance
  letI : TopologicalSpace.SeparableSpace A:=inferInstance
  let f:=TopologicalSpace.denseSeq A
  have L:DenseRange (fun a:A=>a.1):=by
    rw [DenseRange,Subtype.range_coe]
    exact actual_periodic_graph_vector_dense_range H P
  have E:DenseRange (fun n=>(f n).1):=L.comp (TopologicalSpace.denseRange_denseSeq A) continuous_subtype_val
  have F:∀n:ℕ,∃g:ActualPeriodicPhysicalGraph,actualPeriodicGraphVector H P g=(f n).1:=
    fun n=>(f n).2
  choose g G using F
  refine ⟨g,?_⟩
  have J:(fun n=>actualPeriodicGraphVector H P (g n))=(fun n=>(f n).1):=funext G
  rwa [J]

theorem actual_periodic_nested_finite_galerkin_dense {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    ∃g:ℕ→ActualPeriodicPhysicalGraph,
      let W:=fun n:ℕ=>Submodule.span ℝ ((fun k=>actualPeriodicGraphVector H P (g k)) '' (Iic n:Set ℕ))
      Monotone W ∧ (∀n,FiniteDimensional ℝ (W n)) ∧
        Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))) := by
  obtain ⟨g,G⟩:=actual_periodic_graph_dense_sequence H P
  refine ⟨g,?_⟩
  dsimp only
  let f:=fun n=>actualPeriodicGraphVector H P (g n)
  let W:=fun n:ℕ=>Submodule.span ℝ (f '' (Iic n:Set ℕ))
  refine ⟨?_,?_,?_⟩
  · intro m n T
    exact Submodule.span_mono (Set.image_mono (Iic_subset_Iic.mpr T))
  · intro n
    exact FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image f)
  · apply G.mono
    rintro x ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨n,Submodule.subset_span ⟨n,mem_Iic.mpr le_rfl,rfl⟩⟩

#print axioms actual_periodic_nested_finite_galerkin_dense
end AdS4CFT3.DiskQES.Angular
