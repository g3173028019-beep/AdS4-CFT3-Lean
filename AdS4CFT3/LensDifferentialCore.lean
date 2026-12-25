import AdS4CFT3.LensSpectralOperator

/-! Essential self-adjointness on the explicit geometric polynomial core.
The input graph is specified by the stereographic divergence derivatives,
without putting d(d+6) into its definition. Its operator closure is exactly
the transported maximal self-adjoint angular operator. -/
noncomputable section
namespace AdS4CFT3.LensDifferentialCore
open MeasureTheory Gravity ABJM FluxForms SphereChartGeneral LensHarmonicModes LensFischer LensAngularBasis
open LensHilbert LensSpectralOperator
open scoped ENNReal LinearPMap Topology
attribute [local instance] LensHilbert.lens_borel
variable (k : ℕ) [NeZero k]

def inc : C(Lens k,ℂ) →L[ℂ] H k := ContinuousMap.toLp 2 (lensMeasure k) ℂ

def chartPositive (f : C(Lens k,ℂ)) (e : Frame) (y : Coord 7) : ℂ :=
  -lapC (m:=5) (fun z => f (lensChart k e z)) y

def graphGenerators : Set (H k × H k) := {z | ∃ (d : ℕ) (p : totalModes k d) (g : C(Lens k,ℂ)),
  z=(modeVector k d p,inc k g) ∧ ∀ (e : Frame) (y : Coord 7),
    g (lensChart k e y)=chartPositive k (mode k d p) e y }

def graphCore : Submodule ℂ (H k × H k) := Submodule.span ℂ (graphGenerators k)

omit [NeZero k] in
theorem computed (d : ℕ) (p : totalModes k d) (e : Frame) (y : Coord 7) :
    chartPositive k (mode k d p) e y = ((angularEigenvalue d : ℂ) • mode k d p) (lensChart k e y) := by
  change -lapC (m:=5) (fun z => totalLensRestriction k d p (lensChart k e z)) y =
    (angularEigenvalue d : ℂ)*totalLensRestriction k d p (lensChart k e y)
  rw [downstairs_geometric_eigen];simp [angularEigenvalue]

theorem output_unique (d : ℕ) (p : totalModes k d) (g : C(Lens k,ℂ))
    (h : ∀ e y, g (lensChart k e y)=chartPositive k (mode k d p) e y) : g=(angularEigenvalue d:ℂ) • mode k d p := by
  apply ContinuousMap.ext;intro z
  obtain ⟨e,y,rfl⟩ := SphereAtlas.lens_covered k z
  exact (h e y).trans (computed k d p e y)

theorem graphCore_le : graphCore k ≤ (positiveLaplacian k).graph := by
  apply Submodule.span_le.mpr
  rintro _ ⟨d,p,g,rfl,hg⟩
  rw [output_unique k d p g hg,map_smul]
  obtain ⟨hx,hOp⟩ := (mem_eigenspace k _ _).mp (level_eigen k (d:=d) (u:=modeVector k d p) ⟨p,rfl⟩)
  change (modeVector k d p,(angularEigenvalue d:ℂ) • modeVector k d p) ∈ (positiveLaplacian k).graph
  rw [←hOp];exact (positiveLaplacian k).mem_graph ⟨_,hx⟩

theorem generator_witness (d : ℕ) (p : totalModes k d) :
    (modeVector k d p,(angularEigenvalue d:ℂ) • modeVector k d p) ∈ graphGenerators k := by
  refine ⟨d,p,(angularEigenvalue d:ℂ) • mode k d p,?_,fun e y => (computed k d p e y).symm⟩
  rw [map_smul];rfl

theorem graphCore_closure : (graphCore k).topologicalClosure=(positiveLaplacian k).graph := by
  apply le_antisymm (Submodule.topologicalClosure_minimal _ (graphCore_le k) (selfAdjoint k).isClosed)
  rw [positiveLaplacian,HilbertDiagonal.eigen_graph_core]
  apply Submodule.topologicalClosure_mono;apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩;obtain ⟨p,hp⟩ := basis_is_mode k i
  change (harmonicBasis k i,(angularEigenvalue i.1:ℂ) • harmonicBasis k i) ∈ graphCore k
  rw [←hp];exact Submodule.subset_span (generator_witness k i.1 p)

def differentialCore : H k →ₗ.[ℂ] H k := (graphCore k).toLinearPMap

theorem differential_graph : (differentialCore k).graph = graphCore k :=
  Submodule.toLinearPMap_graph_eq _ (fun _ hz h0 => (positiveLaplacian k).graph_fst_eq_zero_snd ((graphCore_le k) hz) h0)

theorem domain_exact : (differentialCore k).domain = lpTower k 2 := by
  rw [←LinearPMap.graph_map_fst_eq_domain,differential_graph,graphCore,Submodule.map_span,
    lpTower,tower,Submodule.map_span]
  congr 1;ext v;constructor
  · rintro ⟨_,⟨d,p,g,rfl,_⟩,rfl⟩;exact ⟨mode k d p,⟨d,p,rfl⟩,rfl⟩
  · rintro ⟨_,⟨d,p,rfl⟩,rfl⟩;exact ⟨_,generator_witness k d p,rfl⟩

theorem core_isClosable : (differentialCore k).IsClosable :=
  ⟨positiveLaplacian k,(congrArg Submodule.topologicalClosure (differential_graph k)).trans (graphCore_closure k)⟩

theorem closure_eq : (differentialCore k).closure = positiveLaplacian k := by
  apply LinearPMap.eq_of_eq_graph
  rw [←(core_isClosable k).graph_closure_eq_closure_graph,differential_graph,graphCore_closure]

theorem core_essentially_selfAdjoint : IsSelfAdjoint (differentialCore k).closure := by rw [closure_eq];exact selfAdjoint k

end AdS4CFT3.LensDifferentialCore
#print axioms AdS4CFT3.LensDifferentialCore.core_essentially_selfAdjoint
