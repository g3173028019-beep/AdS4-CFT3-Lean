import AdS4CFT3.DibaryonNormalSpectrum
import AdS4CFT3.ProjectiveSectionDifferential
/-! Closing the genuine geometric normal Jacobi operator, not merely an
operator stipulated by its eigenvalues. The differential graph is built
from ambient polynomial derivatives; on each interior chart this is
−(Δ_{O(1)}+4), the Euler operator from the quadratic DBI determinant. -/
noncomputable section
namespace AdS4CFT3.DibaryonNormalCore
open ProjectiveBiform ProjectiveBochner ProjectiveSectionL2 ProjectiveSectionBasis DibaryonNormalSpectrum ProjectiveSectionDifferential ToricGram ProjectiveLandauWaves ProjectiveLandauOperator DibaryonNormalDynamics
open scoped BigOperators LinearPMap Topology
def J (P:MixedPolynomial 2):MixedPolynomial 2:=diff 2 P-4 • P
theorem local_action {a b:ℕ} {P:MixedPolynomial 2} (hp:P∈biSpace 2 a b) (hc:(a:ℝ)-b=1) (t p:Vec 2) (ht:Regular t):
    evaluate 2 (J P) t p= -spatialOp (evaluate 2 P) t p:=by
  have G:=geometric 2 hp t p ht;rw [hc] at G
  unfold J;change (MvPolynomial.eval _) (diff 2 P-4 • P)=_
  rw [map_sub,map_nsmul];change evaluate 2 (diff 2 P) t p-4 • evaluate 2 P t p=_
  rw [G,spatialOp];simp [nsmul_eq_mul];ring
theorem harmonic {j:ℕ} (P:harmonicBiforms 2 (1+j) j):J P.val.val=(band j:ℂ) • P.val.val:=by
  rw [J,global_formula 2 P.val.property,show mixedTrace 2 P.val.val=0 from P.property,mul_zero,smul_zero,sub_zero]
  have e:(lambda 2 (1+j) j:ℂ)=(band j:ℂ)+4:=by unfold lambda band;push_cast;ring
  rw [e,add_smul];simp [nsmul_eq_mul,MvPolynomial.smul_eq_C_mul,map_ofNat]
def generators :Set (Space 2 1 × Space 2 1):={z|∃(j:ℕ)(P:harmonicBiforms 2 (1+j) j),
    z.1=mapBlock 2 1 j P ∧ z.2.val=poly 2 (J P.val.val)}
def coreGraph :Submodule ℂ (Space 2 1 × Space 2 1):=Submodule.span ℂ (generators)
theorem generator (j:ℕ) (p:harmonicBiforms 2 (1+j) j):
    (mapBlock 2 1 j p,(band j:ℂ) • mapBlock 2 1 j p)∈generators:=by
  refine ⟨j,p,rfl,?_⟩;rw [harmonic,map_smul];rfl
theorem core_le :coreGraph ≤ (positiveLaplacian).graph:=by
  apply Submodule.span_le.mpr;rintro ⟨x,y⟩ ⟨j,p,rfl,hy⟩
  rw [harmonic,map_smul] at hy
  have ey:y=(band j:ℂ) • mapBlock 2 1 j p:=Subtype.ext hy
  obtain ⟨h,E⟩:=(mem_eigenspace _ _).mp (level_eigen (d:=j) (u:=mapBlock 2 1 j p) ⟨p,rfl⟩)
  rw [ey,←E];exact (positiveLaplacian).mem_graph ⟨_,h⟩
theorem graph_closure :(coreGraph).topologicalClosure=(positiveLaplacian).graph:=by
  apply le_antisymm (Submodule.topologicalClosure_minimal _ (core_le) DibaryonNormalSpectrum.selfAdjoint.isClosed)
  rw [positiveLaplacian,HilbertDiagonal.eigen_graph_core];apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;obtain ⟨p,h⟩:=basis_mode 2 1 i
  change (basis 2 1 i,(band i.1:ℂ) • basis 2 1 i)∈coreGraph
  rw [←h];exact Submodule.subset_span (generator i.1 p)
def core :Space 2 1→ₗ.[ℂ]Space 2 1:=(coreGraph).toLinearPMap
theorem graph_eq :(core).graph=coreGraph:=Submodule.toLinearPMap_graph_eq _ (fun _ hz h0=>(positiveLaplacian).graph_fst_eq_zero_snd (core_le hz) h0)
theorem closure_eq :(core).closure=positiveLaplacian:=by
  have cl:(core).IsClosable:=⟨positiveLaplacian,(congrArg Submodule.topologicalClosure (graph_eq)).trans (graph_closure)⟩
  apply LinearPMap.eq_of_eq_graph;rw [←cl.graph_closure_eq_closure_graph,graph_eq,graph_closure]
theorem self_adjoint :IsSelfAdjoint (core).closure:=by rw [closure_eq];exact DibaryonNormalSpectrum.selfAdjoint
end AdS4CFT3.DibaryonNormalCore
#print axioms AdS4CFT3.DibaryonNormalCore.local_action
#print axioms AdS4CFT3.DibaryonNormalCore.closure_eq
#print axioms AdS4CFT3.DibaryonNormalCore.self_adjoint
