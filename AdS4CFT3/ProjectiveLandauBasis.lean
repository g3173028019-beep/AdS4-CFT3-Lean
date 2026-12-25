import AdS4CFT3.ProjectiveChargedHilbert
import AdS4CFT3.ProjectiveMagneticModes
import AdS4CFT3.ProtectedHarmonic
import Mathlib.Analysis.InnerProductSpace.l2Space
/-! Complete orthonormal Landau basis for the actual U(1)-equivariant L²
space of charge N sections on the dual CP³. Only basis choices inside
degenerate levels are noncanonical. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace AdS4CFT3.ProjectiveLandauBasis
open ABJM ProjectiveChargedHilbert
abbrev Space (N:ℕ):=sector (N:ℤ)
def mapBlock (N j:ℕ):harmonicBiforms (N+j) j→ₗ[ℂ]Space N:=
  (block (N+j) j).codRestrict _ (fun p=>by
    have h:=charged p.val.property
    rw [show ((N+j:ℕ):ℤ)-j=(N:ℤ) by omega] at h;exact h)
theorem mapBlock_inj (N j:ℕ):Function.Injective (mapBlock N j):=fun _ _ h=>block_inj _ _ (congrArg Subtype.val h)
def level (N j:ℕ):Submodule ℂ (Space N):=LinearMap.range (mapBlock N j)
instance (N j:ℕ):Module.Finite ℂ (level N j):=Module.Finite.of_surjective (mapBlock N j).rangeRestrict (by rintro ⟨_,p,hp⟩;exact ⟨p,Subtype.ext hp⟩)
def mult (N j:ℕ):ℕ:=(N+j+3).choose 3*(j+3).choose 3-(N+j+2).choose 3*(j+2).choose 3
theorem level_dim (N j:ℕ):Module.finrank ℂ (level N j)=mult N j:=
  (LinearMap.finrank_range_of_inj (mapBlock_inj N j)).trans (harmonic_bidegree_dimension _ _)
theorem mult_pos (N j:ℕ):0<mult N j:=by
  let p:=ProtectedHarmonic.harmonic (N+j) j
  have ne:p≠0:=fun h=>ProtectedHarmonic.nonzero _ _ (congrArg (fun w:harmonicBiforms (N+j) j=>w.val.val) h)
  letI : Nontrivial (harmonicBiforms (N+j) j):=⟨⟨p,0,ne⟩⟩
  exact lt_of_lt_of_eq (Module.finrank_pos (R:=ℂ) (M:=harmonicBiforms (N+j) j)) (harmonic_bidegree_dimension _ _)
def blockBasis (N j:ℕ):OrthonormalBasis (Fin (mult N j)) ℂ (level N j):=
  (stdOrthonormalBasis ℂ _).reindex (finCongr (level_dim N j))
abbrev Index (N:ℕ):=(j:ℕ) × Fin (mult N j)
def vec (N:ℕ) (i:Index N):Space N:=(blockBasis N i.1 i.2).val
theorem orth {N j k:ℕ} (h:j≠k) {x y:Space N} (hx:x∈level N j) (hy:y∈level N k):inner ℂ x y=0:=by
  obtain ⟨p,rfl⟩:=hx;obtain ⟨q,rfl⟩:=hy;exact grade_orthogonal (by omega) p q
theorem ons (N:ℕ):Orthonormal ℂ (vec N):=by
  refine ⟨fun i=>(blockBasis N i.1).orthonormal.1 i.2,?_⟩;rintro ⟨j,i⟩ ⟨k,a⟩ ne
  by_cases e:j=k
  · subst k;apply (blockBasis N j).orthonormal.2
    intro h;change i=a at h;subst a;exact ne rfl
  · exact orth e (blockBasis N j i).property (blockBasis N k a).property
theorem level_span (N j:ℕ):level N j≤Submodule.span ℂ (Set.range (vec N)):=by
  let W:=Submodule.span ℂ (Set.range (vec N))
  have h:(⊤:Submodule ℂ (level N j))≤W.comap (level N j).subtype:=by
    rw [←(blockBasis N j).toBasis.span_eq,Submodule.span_le];rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨⟨j,a⟩,rfl⟩
  intro v hv;exact h (show (⟨v,hv⟩:level N j)∈(⊤:Submodule ℂ (level N j)) from trivial)
theorem complete (N:ℕ):(Submodule.span ℂ (Set.range (vec N)))ᗮ=⊥:=by
  apply eq_bot_iff.mpr;intro u hu;change u=0;apply Subtype.ext
  apply exact_tests N u.val u.property;intro j p
  have hp:mapBlock N j p∈level N j:=⟨p,rfl⟩
  exact (Submodule.mem_orthogonal' _ _).mp hu (mapBlock N j p) (level_span N j hp)
def basis (N:ℕ):HilbertBasis (Index N) ℂ (Space N):=HilbertBasis.mkOfOrthogonalEqBot (ons N) (complete N)
theorem basis_mode (N:ℕ) (i:Index N):∃p,mapBlock N i.1 p=basis N i:=by
  rw [show ⇑(basis N)=vec N from HilbertBasis.coe_mkOfOrthogonalEqBot _ _]
  exact (blockBasis N i.1 i.2).property
theorem expansion (N:ℕ) (u:Space N):HasSum (fun i=>inner ℂ (basis N i) u • basis N i) u:=by
  simpa only [←(basis N).repr_apply_apply] using (basis N).hasSum_repr u
end AdS4CFT3.ProjectiveLandauBasis
#print axioms AdS4CFT3.ProjectiveLandauBasis.expansion
#print axioms AdS4CFT3.ProjectiveLandauBasis.level_dim
