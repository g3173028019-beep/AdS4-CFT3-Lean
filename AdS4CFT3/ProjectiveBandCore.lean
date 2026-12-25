import AdS4CFT3.ProjectiveBandTheory
/-! Common graph-closure theorem for polynomial projective differentials
with known harmonic-block action. Admits magnetic and neutral sectors. -/
noncomputable section
namespace AdS4CFT3.ProjectiveBandCore
open ProjectiveSectionL2 ProjectiveSectionBasis ProjectiveBiform ProjectiveBandTheory
open scoped BigOperators LinearPMap Topology
variable (n N:ℕ) (A:MixedPolynomial n→MixedPolynomial n) (band:ℕ→ℝ)
def Acts:Prop:=∀(j:ℕ)(P:harmonicBiforms n (N+j) j),A P.val.val=(band j:ℂ) • P.val.val
def generators :Set (Space n N × Space n N):={z|∃(j:ℕ)(P:harmonicBiforms n (N+j) j),
    z.1=mapBlock n N j P ∧ z.2.val=poly n (A P.val.val)}
def coreGraph :Submodule ℂ (Space n N × Space n N):=Submodule.span ℂ ((generators n N A))
theorem generator (ok:Acts n N A band) (j:ℕ) (p:harmonicBiforms n (N+j) j):
    (mapBlock n N j p,(band j:ℂ) • mapBlock n N j p)∈(generators n N A):=by
  refine ⟨j,p,rfl,?_⟩;rw [ok,map_smul];rfl
theorem core_le (ok:Acts n N A band):(coreGraph n N A) ≤ ((positiveLaplacian n N band)).graph:=by
  apply Submodule.span_le.mpr;rintro ⟨x,y⟩ ⟨j,p,rfl,hy⟩
  rw [ok j p,map_smul] at hy
  have ey:y=(band j:ℂ) • mapBlock n N j p:=Subtype.ext hy
  obtain ⟨h,E⟩:=((mem_eigenspace n N band) _ _).mp (level_eigen n N band (d:=j) (u:=mapBlock n N j p) ⟨p,rfl⟩)
  rw [ey,←E];exact ((positiveLaplacian n N band)).mem_graph ⟨_,h⟩
theorem graph_closure (ok:Acts n N A band):((coreGraph n N A)).topologicalClosure=((positiveLaplacian n N band)).graph:=by
  apply le_antisymm (Submodule.topologicalClosure_minimal _ ((core_le n N A band ok)) (ProjectiveBandTheory.selfAdjoint n N band).isClosed)
  rw [positiveLaplacian,HilbertDiagonal.eigen_graph_core];apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;obtain ⟨p,h⟩:=basis_mode n N i
  change (basis n N i,(band i.1:ℂ) • basis n N i)∈(coreGraph n N A)
  rw [←h];exact Submodule.subset_span ((generator n N A band ok) i.1 p)
def core :Space n N→ₗ.[ℂ]Space n N:=((coreGraph n N A)).toLinearPMap
theorem graph_eq (ok:Acts n N A band):((core n N A)).graph=(coreGraph n N A):=Submodule.toLinearPMap_graph_eq _ (fun _ hz h0=>((positiveLaplacian n N band)).graph_fst_eq_zero_snd ((core_le n N A band ok) hz) h0)
theorem closure_eq (ok:Acts n N A band):((core n N A)).closure=(positiveLaplacian n N band):=by
  have cl:((core n N A)).IsClosable:=⟨(positiveLaplacian n N band),(congrArg Submodule.topologicalClosure ((graph_eq n N A band ok))).trans ((graph_closure n N A band ok))⟩
  apply LinearPMap.eq_of_eq_graph;rw [←cl.graph_closure_eq_closure_graph,(graph_eq n N A band ok),(graph_closure n N A band ok)]
theorem self_adjoint (ok:Acts n N A band):IsSelfAdjoint ((core n N A)).closure:=by rw [(closure_eq n N A band ok)];exact (ProjectiveBandTheory.selfAdjoint n N band)
end AdS4CFT3.ProjectiveBandCore
#print axioms AdS4CFT3.ProjectiveBandCore.closure_eq
#print axioms AdS4CFT3.ProjectiveBandCore.self_adjoint
