import AdS4CFT3.D4FluxActualABJMChiralSignedAngularLetters

/-! # Genuine signed protected finite-N angular collections

The signed chiral row Fock labels have a faithful bijection
to multisets of the literal genuine maximal-R angular basis
labels. The total degree is D, exact physical Hopf charge Q,
and the number of nonempty letters is ≤N. Every individual
letter is allowed by its signed Gauss condition, including
neutral and negative charge. For k≥2 all are kinetically
active and the finite-N stability threshold is controlled
by degree-two mesons rather than k-positive-only row cost.
This is actual classical protected counting and a physical
angular/mass dictionary, not an assertion of interacting
bulk quantum multiparticle states. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedAngularCollections
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralSignedOrbitSector (signedSector)
open D4FluxActualABJMChiralSignedFockLabels (SignedFock valid signedBagCharge actual_signed_Fock_count signed_particle_bound)
open D4FluxActualABJMChiralSignedAngularLetters
  (AngularLetter encodeRow decodeRow decode_degree decode_charge decode_nonempty decode_encode encode_decode decode_injective every_signed_letter_active)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow)
open D4FluxKKTraceFluxScalarMixing (kinetic)
variable (k D:ℕ) (Q:ℤ)
def totalDegree (s:Multiset (AngularLetter k D)):ℕ:=(s.map (fun e=>e.val.degree)).sum
def totalHopf (s:Multiset (AngularLetter k D)):ℤ:=(s.map (fun e=>signedWeight (e.val:Fin 4→ℕ))).sum
abbrev AngularCollection (N:ℕ):={s:Multiset (AngularLetter k D)//totalDegree k D s=D∧totalHopf k D s=Q∧s.card≤N}
def toAngular {N:ℕ} (s:SignedFock k D Q N):AngularCollection k D Q N:=by
  have H:∀r∈s.val.val,r≠emptyRow 1 D∧(k:ℤ)∣signedWeight r.val:=
    fun r hr=>⟨fun E=>s.val.property.1 (E▸hr),s.property.1 r hr⟩
  let t:=s.val.val.pmap (encodeRow k D) H
  refine ⟨t,?_,?_,?_⟩
  · rw [totalDegree,Multiset.map_pmap]
    change (s.val.val.pmap (fun r h=>(encodeRow k D r h).val.degree) H).sum=D
    have E:(s.val.val.pmap (fun r h=>(encodeRow k D r h).val.degree) H)=s.val.val.map (fun r=>weight r.val):=by
      rw [←Multiset.pmap_eq_map (f:=fun r:RowAlphabet 1 D=>weight r.val) (H:=H)]
      apply Multiset.pmap_congr
      intro r _ h _
      rw [←decode_degree,decode_encode]
    rw [E];exact s.val.property.2.1
  · rw [totalHopf,Multiset.map_pmap]
    change (s.val.val.pmap (fun r h=>signedWeight ((encodeRow k D r h).val:Fin 4→ℕ)) H).sum=Q
    have E:(s.val.val.pmap (fun r h=>signedWeight ((encodeRow k D r h).val:Fin 4→ℕ)) H)=
        s.val.val.map (fun r=>signedWeight r.val):=by
      rw [←Multiset.pmap_eq_map (f:=fun r:RowAlphabet 1 D=>signedWeight r.val) (H:=H)]
      apply Multiset.pmap_congr
      intro r _ h _
      rw [←decode_charge,decode_encode]
    rw [E];exact s.property.2
  · rw [Multiset.card_pmap]
    exact s.val.property.2.2
def fromAngular {N:ℕ} (s:AngularCollection k D Q N):SignedFock k D Q N:=by
  let t:=s.val.map (decodeRow k D)
  refine ⟨⟨t,?_,?_,?_⟩,?_,?_⟩
  · intro H
    obtain ⟨r,_,E⟩:=Multiset.mem_map.mp H
    exact decode_nonempty k D r E
  · change (t.map (fun r=>weight r.val)).sum=D
    rw [Multiset.map_map]
    simpa only [Function.comp_def,decode_degree,totalDegree] using s.property.1
  · rw [Multiset.card_map]
    exact s.property.2.2
  · intro r hr
    obtain ⟨e,_,rfl⟩:=Multiset.mem_map.mp hr
    exact e.property.2.1
  · change (t.map (fun r=>signedWeight r.val)).sum=Q
    rw [Multiset.map_map]
    exact s.property.2.1
theorem from_to {N:ℕ} (s:SignedFock k D Q N):fromAngular k D Q (toAngular k D Q s)=s:=by
  apply Subtype.ext
  apply Subtype.ext
  simp only [toAngular,fromAngular,Multiset.map_pmap]
  have E:(s.val.val.pmap (fun r h=>decodeRow k D (encodeRow k D r h))
      (fun r hr=>⟨fun E=>s.val.property.1 (E▸hr),s.property.1 r hr⟩))=
      s.val.val.pmap (fun r (_:r≠emptyRow 1 D∧(k:ℤ)∣signedWeight r.val)=>r)
      (fun r hr=>⟨fun E=>s.val.property.1 (E▸hr),s.property.1 r hr⟩):=by
    apply Multiset.pmap_congr
    intro r _ h _
    exact decode_encode k D r h
  rw [E,Multiset.pmap_eq_map]
  simp
theorem to_from {N:ℕ} (s:AngularCollection k D Q N):toAngular k D Q (fromAngular k D Q s)=s:=by
  apply Subtype.ext
  apply Multiset.map_injective (decode_injective k D)
  exact congrArg (fun f:SignedFock k D Q N=>f.val.val) (from_to k D Q (fromAngular k D Q s))
def exact_angular_collection_equiv (N:ℕ):SignedFock k D Q N≃AngularCollection k D Q N where
  toFun:=toAngular k D Q
  invFun:=fromAngular k D Q
  left_inv:=from_to k D Q
  right_inv:=to_from k D Q
instance (N:ℕ):Fintype (AngularCollection k D Q N):=Fintype.ofEquiv _ (exact_angular_collection_equiv k D Q N)
theorem exact_signed_angular_count (N:ℕ):
    Module.finrank ℂ (signedSector N k D Q)=Fintype.card (AngularCollection k D Q N):=by
  rw [actual_signed_Fock_count]
  exact Fintype.card_congr (exact_angular_collection_equiv k D Q N)
theorem all_active {N:ℕ} (hk:2≤k) (s:AngularCollection k D Q N) (e:AngularLetter k D) (_he:e∈s.val):
    0 < kinetic e.val.degree:=every_signed_letter_active k D hk e
theorem angular_particle_bound {N:ℕ} (hk:2≤k) (s:AngularCollection k D Q N):2*s.val.card≤D:=by
  have E:=signed_particle_bound k D Q N hk (fromAngular k D Q s)
  change 2*(s.val.map (decodeRow k D)).card≤D at E
  rwa [Multiset.card_map] at E
end AdS4CFT3.D4FluxActualABJMChiralSignedAngularCollections
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedAngularCollections.exact_signed_angular_count
