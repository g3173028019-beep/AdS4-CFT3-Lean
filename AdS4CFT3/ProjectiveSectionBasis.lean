import AdS4CFT3.ProjectiveSectionL2
import Mathlib.Analysis.InnerProductSpace.l2Space
/-! Hilbert basis in all integer nonnegative charges on CPⁿ. The
fixed-level multiplicity is the kernel rank of a concrete trace map.
The construction allows empty higher blocks in the exceptional CP⁰ case. -/
noncomputable section
namespace AdS4CFT3.ProjectiveSectionBasis
open ProjectiveSectionL2 ProjectiveBiform
variable (n:ℕ)
abbrev Space (N:ℕ):=(sector n) (N:ℤ)
def mapBlock (N j:ℕ):(harmonicBiforms n) (N+j) j→ₗ[ℂ](Space n) N:=
  ((block n) (N+j) j).codRestrict _ (fun p=>by
    have h:=(charged n) p.val.property
    rw [show ((N+j:ℕ):ℤ)-j=(N:ℤ) by omega] at h;exact h)
theorem mapBlock_inj (N j:ℕ):Function.Injective ((mapBlock n) N j):=fun _ _ h=>(block_inj n) _ _ (congrArg Subtype.val h)
def level (N j:ℕ):Submodule ℂ ((Space n) N):=LinearMap.range ((mapBlock n) N j)
instance (N j:ℕ):Module.Finite ℂ ((level n) N j):=Module.Finite.of_surjective ((mapBlock n) N j).rangeRestrict (by rintro ⟨_,p,hp⟩;exact ⟨p,Subtype.ext hp⟩)
def mult (N j:ℕ):ℕ:=Module.finrank ℂ ((harmonicBiforms n) (N+j) j)
theorem level_dim (N j:ℕ):Module.finrank ℂ ((level n) N j)=(mult n) N j:=LinearMap.finrank_range_of_inj ((mapBlock_inj n) N j)
def blockBasis (N j:ℕ):OrthonormalBasis (Fin ((mult n) N j)) ℂ ((level n) N j):=
  (stdOrthonormalBasis ℂ _).reindex (finCongr ((level_dim n) N j))
abbrev Index (N:ℕ):=(j:ℕ) × Fin ((mult n) N j)
def vec (N:ℕ) (i:(Index n) N):(Space n) N:=((blockBasis n) N i.1 i.2).val
theorem orth {N j k:ℕ} (h:j≠k) {x y:(Space n) N} (hx:x∈(level n) N j) (hy:y∈(level n) N k):inner ℂ x y=0:=by
  obtain ⟨p,rfl⟩:=hx;obtain ⟨q,rfl⟩:=hy;exact (grade_orthogonal n) (by omega) p q
theorem ons (N:ℕ):Orthonormal ℂ ((vec n) N):=by
  refine ⟨fun i=>((blockBasis n) N i.1).orthonormal.1 i.2,?_⟩;rintro ⟨j,i⟩ ⟨k,a⟩ ne
  by_cases e:j=k
  · subst k;apply ((blockBasis n) N j).orthonormal.2
    intro h;change i=a at h;subst a;exact ne rfl
  · exact (orth n) e ((blockBasis n) N j i).property ((blockBasis n) N k a).property
theorem level_span (N j:ℕ):(level n) N j≤Submodule.span ℂ (Set.range ((vec n) N)):=by
  let W:=Submodule.span ℂ (Set.range ((vec n) N))
  have h:(⊤:Submodule ℂ ((level n) N j))≤W.comap ((level n) N j).subtype:=by
    rw [←((blockBasis n) N j).toBasis.span_eq,Submodule.span_le];rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨⟨j,a⟩,rfl⟩
  intro v hv;exact h (show (⟨v,hv⟩:(level n) N j)∈(⊤:Submodule ℂ ((level n) N j)) from trivial)
theorem complete (N:ℕ):(Submodule.span ℂ (Set.range ((vec n) N)))ᗮ=⊥:=by
  apply eq_bot_iff.mpr;intro u hu;change u=0;apply Subtype.ext
  apply (exact_tests n) N u.val u.property;intro j p
  have hp:(mapBlock n) N j p∈(level n) N j:=⟨p,rfl⟩
  exact (Submodule.mem_orthogonal' _ _).mp hu ((mapBlock n) N j p) ((level_span n) N j hp)
def basis (N:ℕ):HilbertBasis ((Index n) N) ℂ ((Space n) N):=HilbertBasis.mkOfOrthogonalEqBot ((ons n) N) ((complete n) N)
theorem basis_mode (N:ℕ) (i:(Index n) N):∃p,(mapBlock n) N i.1 p=(basis n) N i:=by
  rw [show ⇑((basis n) N)=(vec n) N from HilbertBasis.coe_mkOfOrthogonalEqBot _ _]
  exact ((blockBasis n) N i.1 i.2).property
theorem expansion (N:ℕ) (u:(Space n) N):HasSum (fun i=>inner ℂ ((basis n) N i) u • (basis n) N i) u:=by
  simpa only [←((basis n) N).repr_apply_apply] using ((basis n) N).hasSum_repr u
end AdS4CFT3.ProjectiveSectionBasis
#print axioms AdS4CFT3.ProjectiveSectionBasis.expansion
#print axioms AdS4CFT3.ProjectiveSectionBasis.level_dim
