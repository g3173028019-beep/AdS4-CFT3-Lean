import AdS4CFT3.CP2FormHilbert
import AdS4CFT3.HilbertDiagonal
import AdS4CFT3.HilbertResolvent
/-! An actual Hilbert basis and Hodge spectral operator on the full
projective (1,0)-form Hilbert space. Its normalized vectors lie in the
differential polynomial eigensections, rather than only in a model ℓ². -/
noncomputable section
namespace AdS4CFT3.CP2FormBasis
open CP2FormHilbert CP2FormL2 CP2FormComplete CP2FormBand HilbertDiagonal
open scoped LinearPMap Topology
def count:Label→ℕ:=Sum.elim (fun m=>Module.finrank ℂ (H (m+1) (m+1))) (fun j=>Module.finrank ℂ (H j (j+3)))
theorem ranks (l:Label):Module.finrank ℂ (block l)=count l:=by
 cases l with
 | inl m=>exact LinearMap.finrank_range_of_inj (g_inj m)
 | inr m=>exact LinearMap.finrank_range_of_inj (c_inj m)
instance (l:Label):Module.Finite ℂ (block l):=by
 cases l with
 | inl m=>exact Module.Finite.of_surjective (gPlace m).rangeRestrict (by rintro ⟨_,p,h⟩;exact ⟨p,Subtype.ext h⟩)
 | inr m=>exact Module.Finite.of_surjective (cPlace m).rangeRestrict (by rintro ⟨_,p,h⟩;exact ⟨p,Subtype.ext h⟩)
def ob (l:Label):OrthonormalBasis (Fin (count l)) ℂ (block l):=(stdOrthonormalBasis ℂ _).reindex (finCongr (ranks l))
abbrev Ix:=Σl:Label,Fin (count l)
def unit (i:Ix):F:=(ob i.1 i.2).val
theorem ons:Orthonormal ℂ unit:=by
 refine ⟨fun i=>(ob i.1).orthonormal.1 i.2,?_⟩
 rintro ⟨l,i⟩ ⟨m,j⟩ hn;by_cases e:l=m
 · subst m;apply (ob l).orthonormal.2;intro h;change i=j at h;subst j;exact hn rfl
 · exact orth e (ob l i).property (ob m j).property
theorem block_span (l:Label):block l≤Submodule.span ℂ (Set.range unit):=by
 let S:=Submodule.span ℂ (Set.range unit)
 have H:(⊤:Submodule ℂ (block l))≤S.comap (block l).subtype:=by
  rw [←(ob l).toBasis.span_eq,Submodule.span_le];rintro _ ⟨a,rfl⟩
  exact Submodule.subset_span ⟨⟨l,a⟩,rfl⟩
 intro x h;exact H (show (⟨x,h⟩:block l)∈(⊤:Submodule ℂ (block l)) from trivial)
theorem dense_span:⊤≤(Submodule.span ℂ (Set.range unit)).topologicalClosure:=by
 let S:=Submodule.span ℂ (Set.range unit)
 let J:=PiLp.continuousLinearEquiv 2 ℂ (fun _:Fin 3=>U)
 let W:=((S.map F.subtype).topologicalClosure).comap J.symm.toLinearEquiv.toLinearMap
 have closedW:IsClosed (W:Set VecL):=(S.map F.subtype).isClosed_topologicalClosure.preimage J.symm.continuous
 have hg (m:ℕ) (f:H (m+1) (m+1)):G m f∈W:=by
  change J.symm (G m f)∈(S.map F.subtype).topologicalClosure
  rw [←gf m f];apply (S.map F.subtype).le_topologicalClosure
  exact ⟨gPlace m f,block_span (.inl m) ⟨f,rfl⟩,rfl⟩
 have hc (m:ℕ) (g:H m (m+3)):C m g∈W:=by
  change J.symm (C m g)∈(S.map F.subtype).topologicalClosure
  rw [←cf m g];apply (S.map F.subtype).le_topologicalClosure
  exact ⟨cPlace m g,block_span (.inr m) ⟨g,rfl⟩,rfl⟩
 intro x _;change x∈closure (S:Set F)
 rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
 change x.val.ofLp∈W
 exact complete W closedW hg hc _ ((mem_F x.val).mp x.property).2 ((mem_F x.val).mp x.property).1
def basis:HilbertBasis Ix ℂ F:=HilbertBasis.mk ons dense_span
theorem unit_eq (i:Ix):basis i=unit i:=by rw [basis,HilbertBasis.coe_mk]
theorem unit_mem (i:Ix):basis i∈block i.1:=by rw [unit_eq];exact (ob i.1 i.2).property
theorem expansion (u:F):HasSum (fun i=>inner ℂ (basis i) u • basis i) u:=by
 simpa only [←basis.repr_apply_apply] using basis.hasSum_repr u
def band:Label→ℝ:=Sum.elim (fun m=>4*((m:ℝ)+1)*(m+3)) (fun j=>4*((j:ℝ)+2)*(j+3))
def lam (i:Ix):ℝ:=band i.1
def hodge:F→ₗ.[ℂ]F:=operator basis lam
theorem selfAdjoint:IsSelfAdjoint hodge:=operator_selfAdjoint _ _
theorem domain (x:F):x∈hodge.domain ↔ Memℓp (fun i:Ix=>(lam i:ℂ)*basis.repr x i) 2:=Iff.rfl
theorem eigen {l:Label} {u:F} (hu:u∈block l):∃h:u∈hodge.domain,hodge ⟨u,h⟩=(band l:ℂ) • u:=by
 have E (i:Ix):(lam i:ℂ)*basis.repr u i=(band l:ℂ)*basis.repr u i:=by
  by_cases h:i.1=l
  · simp [lam,h]
  · have off:=orth h (unit_mem i) hu
    rw [basis.repr_apply_apply,off,mul_zero,mul_zero]
 have hd:u∈hodge.domain:=by
  rw [domain];simp only [E];exact (basis.repr u).memℓp.const_mul (band l:ℂ)
 refine ⟨hd,basis.repr.injective ?_⟩
 ext i;rw [map_smul];change basis.repr (operator basis lam ⟨u,hd⟩) i=_
 rw [repr_operator];exact E i
end AdS4CFT3.CP2FormBasis
#print axioms AdS4CFT3.CP2FormBasis.expansion
#print axioms AdS4CFT3.CP2FormBasis.selfAdjoint
#print axioms AdS4CFT3.CP2FormBasis.eigen
