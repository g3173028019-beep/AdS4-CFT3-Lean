import AdS4CFT3.D4FluxActualProtectedFockDictionary

/-! # Actual finite-rank holomorphic KK-particle labels

At level k and total positive topological charge J, a particle
letter is exactly a positive four-flavor mixed monomial of weight
k*m≤kJ with m≥1. The actual row monomials provide the extremal-charge KK angular labels. Actual harmonic restriction is a separate physical comparison. The positive-particle multisets counted by
the actual Cartan polynomial algebra may therefore be labelled by
these genuine bulk angular modes with the same topological charge.
Padding with zero branes gives the finite-N bound on particle
number; for N≥J it is redundant. This is the classical holomorphic
protected counting dictionary, not a derivation of interacting
gravitational multiparticle states or bulk quantum normalization.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedKKParticleLabels
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet Label)
open D4FluxActualResidualOccupancyLabels (weightHom)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow row_nonempty_positive)
open D4FluxActualProtectedFockDictionary (Fock actual_fock_equiv)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualMultiflavorGeneratorCount (PositiveGenerator)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualResidualHilbertSpace (sector actual_hilbert_coefficient)

variable (k J:ℕ)
abbrev Particle:=PositiveGenerator J k
def forget (r:Particle k J):RowAlphabet k (k*J):=⟨r.val,r.property.1,r.property.2.1⟩
theorem forget_inj:Function.Injective (forget k J):=by
  intro r s E
  exact Subtype.ext (congrArg (fun t:RowAlphabet k (k*J)=>t.val) E)
theorem forget_nonempty (r:Particle k J):forget k J r≠emptyRow k (k*J):=by
  intro h
  have E:=congrArg (fun r:RowAlphabet k (k*J)=>weight r.val) h
  change weight r.val=weight (emptyRow k (k*J)).val at E
  rw [D4FluxActualHolomorphicFiniteRankStability.empty_weight] at E
  exact (Nat.ne_of_gt r.property.2.2) E
def lift (r:RowAlphabet k (k*J)) (h:r≠emptyRow k (k*J)):Particle k J:=
  ⟨r.val,r.property.1,r.property.2,row_nonempty_positive k (k*J) r h⟩
theorem forget_lift (r:RowAlphabet k (k*J)) (h:r≠emptyRow k (k*J)):
    forget k J (lift k J r h)=r:=Subtype.ext rfl
def particleWeight (s:Multiset (Particle k J)):ℕ:=(s.map (fun r=>weight r.val)).sum
abbrev Collection (N:ℕ):={s:Multiset (Particle k J)//particleWeight k J s=k*J∧s.card≤N}
def collect {N:ℕ} (s:Fock k (k*J) N):Collection k J N:=by
  have H:∀r∈s.val,r≠emptyRow k (k*J):=fun r hr E=>s.property.1 (E ▸ hr)
  let t:Multiset (Particle k J):=s.val.pmap (lift k J) H
  refine ⟨t,?_,?_⟩
  · rw [particleWeight,Multiset.map_pmap]
    change (s.val.pmap (fun r (_:r≠emptyRow k (k*J))=>weight r.val) H).sum=_
    rw [Multiset.pmap_eq_map]
    exact s.property.2.1
  · rw [Multiset.card_pmap]
    exact s.property.2.2
def unpack {N:ℕ} (s:Collection k J N):Fock k (k*J) N:=by
  let t:=s.val.map (forget k J)
  refine ⟨t,?_,?_,?_⟩
  · intro H
    obtain ⟨r,_,E⟩:=Multiset.mem_map.mp H
    exact forget_nonempty k J r E
  · change (Multiset.map (fun r:RowAlphabet k (k*J)=>weight r.val) t).sum=k*J
    rw [Multiset.map_map]
    exact s.property.1
  · rw [Multiset.card_map]
    exact s.property.2
theorem unpack_collect {N:ℕ} (s:Fock k (k*J) N):unpack k J (collect k J s)=s:=by
  apply Subtype.ext
  simp only [collect,unpack,Multiset.map_pmap]
  have F:(s.val.pmap (fun r h=>forget k J (lift k J r h)) (fun r hr E=>s.property.1 (E ▸ hr)))=
      s.val.pmap (fun r (_:r≠emptyRow k (k*J))=>r) (fun r hr E=>s.property.1 (E ▸ hr)):=by
    apply Multiset.pmap_congr
    intro r _ h₁ _
    exact forget_lift k J r h₁
  rw [F,Multiset.pmap_eq_map];simp
theorem collect_unpack {N:ℕ} (s:Collection k J N):collect k J (unpack k J s)=s:=by
  apply Subtype.ext
  apply Multiset.map_injective (forget_inj k J)
  exact congrArg Subtype.val (unpack_collect k J (unpack k J s))
def particle_collection_equiv (N:ℕ):Fock k (k*J) N≃Collection k J N where
  toFun:=collect k J
  invFun:=unpack k J
  left_inv:=unpack_collect k J
  right_inv:=collect_unpack k J
def actual_basis_labels (N:ℕ):Label N k (k*J)≃Collection k J N:=
  (actual_fock_equiv k (k*J) N).trans (particle_collection_equiv k J N)
instance collectionFintype (N:ℕ):Fintype (Collection k J N):=
  Fintype.ofEquiv (Label N k (k*J)) (actual_basis_labels k J N)
theorem exact_particle_count (N:ℕ) [NeZero k]:
    Module.finrank ℂ (sector N k (k*J))=Fintype.card (Collection k J N):=by
  rw [actual_hilbert_coefficient]
  exact Fintype.card_congr (actual_basis_labels k J N)
end AdS4CFT3.D4FluxActualProtectedKKParticleLabels
#print axioms AdS4CFT3.D4FluxActualProtectedKKParticleLabels.actual_basis_labels
