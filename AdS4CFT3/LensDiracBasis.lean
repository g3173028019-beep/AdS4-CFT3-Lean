import AdS4CFT3.LensSpinorBlocks
import AdS4CFT3.HilbertDiagonal
/-! Complete chiral eigenspinor Hilbert basis, the self-adjoint spherical
Dirac operator and its physical polynomial graph core on S⁷/μₖ. -/
noncomputable section
namespace AdS4CFT3.LensDiracBasis
open Gravity HopfClifford SevenSpinPolynomials SevenDiracOrbifold LensSpinorSections MonogenicRestriction
open LensSpinorBlocks LensSpinorL2 SpinorEigenDensity HilbertDiagonal RoundSevenDirac
open scoped InnerProductSpace

def count (k:ℕ) [NeZero k] (t:ℤ) (l:Label):ℕ:=Module.finrank ℂ (Modes k t l.1 l.2)
def orthobasis (k:ℕ) [NeZero k] (t:ℤ) (l:Label):OrthonormalBasis (Fin (count k t l)) ℂ (block k t l):=
  (stdOrthonormalBasis ℂ _).reindex (finCongr (rank k t l))
abbrev Index (k:ℕ) [NeZero k] (t:ℤ):=Σl:Label,Fin (count k t l)
def unit (k:ℕ) [NeZero k] (t:ℤ) (i:Index k t):E k t:=(orthobasis k t i.1 i.2).val

theorem orthonormal (k:ℕ) [NeZero k] (t:ℤ):Orthonormal ℂ (unit k t):=by
  refine ⟨fun i=>(orthobasis k t i.1).orthonormal.1 i.2,?_⟩
  rintro ⟨l,i⟩ ⟨m,j⟩ hn
  by_cases e:l=m
  · subst m;apply (orthobasis k t l).orthonormal.2
    intro h;change i=j at h;subst j;exact hn rfl
  · exact orthogonal e (orthobasis k t l i).property (orthobasis k t m j).property

theorem block_span (k:ℕ) [NeZero k] (t:ℤ) (l:Label):block k t l≤Submodule.span ℂ (Set.range (unit k t)):=by
  let S:=Submodule.span ℂ (Set.range (unit k t))
  have h:(⊤:Submodule ℂ (block k t l))≤S.comap (block k t l).subtype:=by
    rw [←(orthobasis k t l).toBasis.span_eq,Submodule.span_le];rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨⟨l,a⟩,rfl⟩
  intro v hv;exact h (show (⟨v,hv⟩:block k t l)∈(⊤:Submodule ℂ (block k t l)) from trivial)

theorem dense_span (k:ℕ) [NeZero k] (t:ℤ):⊤≤(Submodule.span ℂ (Set.range (unit k t))).topologicalClosure:=by
  let S:=Submodule.span ℂ (Set.range (unit k t))
  have h:(L2core k t)≤S.map (E k t).subtype:=by
    rw [L2core,space,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨d,b,F,rfl⟩,rfl⟩
    refine ⟨place k t (d,b) F,block_span k t (d,b) ⟨F,rfl⟩,rfl⟩
  intro x _
  change x∈closure (S:Set (E k t))
  rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  change x.val∈(S.map (E k t).subtype).topologicalClosure
  apply Submodule.topologicalClosure_mono h
  rw [complete];exact x.property

def basis (k:ℕ) [NeZero k] (t:ℤ):HilbertBasis (Index k t) ℂ (E k t):=HilbertBasis.mk (orthonormal k t) (dense_span k t)
theorem basis_at (k:ℕ) [NeZero k] (t:ℤ) (i:Index k t):basis k t i=unit k t i:=congrFun (HilbertBasis.coe_mk _ _) i

def frequency (R:ℝ) (l:Label):ℝ:=if l.2 then -((l.1:ℝ)+7/2)/R else ((l.1:ℝ)+7/2)/R
def op (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):E k t→ₗ.[ℂ]E k t:=operator (basis k t) (fun i=>frequency R i.1)
theorem selfAdjoint (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):IsSelfAdjoint (op k t R):=operator_selfAdjoint _ _

theorem geometric (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (hR:R≠0) (i:Index k t):
    ∃F:Modes k t i.1.1 i.1.2,place k t i.1 F=basis k t i ∧
    ∀ u:SevenSphere,let n:=LensKillingSpinors.normal u;let a:=representative i.1.2 F.val.val
      angular R n (value n a) (jet a n)=(frequency R i.1:ℂ) • value n a:=by
  rw [basis_at];obtain ⟨F,h⟩:unit k t i∈block k t i.1:=(orthobasis k t i.1 i.2).property
  refine ⟨F,h,?_⟩;intro u;dsimp only
  have hh:=ladder F.val.property.1.1 (show dirac F.val.val=0 from F.property) R hR _ (LensKillingSpinors.normal_unit u)
  rcases i with ⟨⟨d,b⟩,j⟩;cases b <;> simp only [representative,frequency,Bool.false_eq_true,if_false,if_true] <;> push_cast
  · exact hh.2
  · exact hh.1

theorem basis_graph (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):
    (op k t R).graph=(Submodule.span ℂ (Set.range (fun i:Index k t=>(basis k t i,(frequency R i.1:ℂ) • basis k t i)))).topologicalClosure:=
  eigen_graph_core _ _

theorem expansion (k:ℕ) [NeZero k] (t:ℤ) (x:E k t):HasSum (fun i=>inner ℂ (basis k t i) x • basis k t i) x:=by
  simpa only [←(basis k t).repr_apply_apply] using (basis k t).hasSum_repr x

end AdS4CFT3.LensDiracBasis
#print axioms AdS4CFT3.LensDiracBasis.geometric
#print axioms AdS4CFT3.LensDiracBasis.selfAdjoint
#print axioms AdS4CFT3.LensDiracBasis.expansion
