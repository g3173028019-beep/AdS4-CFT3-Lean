import AdS4CFT3.D4FluxActualHolomorphicFiniteRankStability

/-! # Exact positive-particle Fock labels and the finite-rank cutoff

The zero row of the level-k Cartan ring is the empty brane.
Remove all zero rows from an actual homogeneous orbit label:
this produces a multiset of genuine positive holomorphic KK
letters (four-flavor row monomials of weights k,2k,...), with the
same total weight, and with at most N occupied branes. Conversely
pad such a multiset with enough empty branes. These operations
are proved mutually inverse on the actual labels. For N≥J, at
weight kJ the rank bound is redundant. This is an actual
polynomial/bosonic multiparticle correspondence in the classical
holomorphic protected sector, not an interacting supergravity
Fock-space decomposition at finite 1/N. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedFockDictionary
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet Label bagWeight)
open D4FluxActualResidualOccupancyLabels (weightHom)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow empty_weight nonempty_multiset_weight)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualResidualHilbertSpace (sector actual_hilbert_coefficient)
local instance (k D:ℕ):DecidableEq (RowAlphabet k D):=Classical.decEq _
variable (k D:ℕ)
def positivePart (s:Multiset (RowAlphabet k D)):Multiset (RowAlphabet k D):=
  s.filter (fun r=>r≠emptyRow k D)
def emptyPart (s:Multiset (RowAlphabet k D)):Multiset (RowAlphabet k D):=
  s.filter (fun r=>r=emptyRow k D)
theorem partition_rows (s:Multiset (RowAlphabet k D)):
    positivePart k D s+emptyPart k D s=s:=by
  simpa [positivePart,emptyPart] using (Multiset.filter_add_not (fun r=>r≠emptyRow k D) s)
theorem positive_no_empty (s:Multiset (RowAlphabet k D)):
    emptyRow k D∉positivePart k D s:=by simp [positivePart]
theorem emptyPart_replicate (s:Multiset (RowAlphabet k D)):
    emptyPart k D s=Multiset.replicate (emptyPart k D s).card (emptyRow k D):=by
  apply Multiset.eq_replicate_card.mpr
  intro r hr
  exact (Multiset.mem_filter.mp hr).2
theorem weight_empty_replicate (n:ℕ):
    weightHom k D (Multiset.replicate n (emptyRow k D))=0:=by
  change (Multiset.map (fun r=>weight r.val) (Multiset.replicate n (emptyRow k D))).sum=0
  rw [Multiset.map_replicate,Multiset.sum_replicate,empty_weight]
  simp
theorem weight_positive (s:Multiset (RowAlphabet k D)):
    weightHom k D (positivePart k D s)=weightHom k D s:=by
  have E:=congrArg (weightHom k D) (partition_rows k D s)
  rw [map_add,emptyPart_replicate k D s,weight_empty_replicate,add_zero] at E
  exact E
theorem card_positive_le (s:Multiset (RowAlphabet k D)):
    (positivePart k D s).card≤s.card:=by
  have E:=congrArg Multiset.card (partition_rows k D s)
  rw [Multiset.card_add] at E
  omega
abbrev Fock (N:ℕ):={s:Multiset (RowAlphabet k D)//
  emptyRow k D∉s ∧ weightHom k D s=D ∧ s.card≤N}
def strip {N:ℕ} (s:Label N k D):Fock k D N:=⟨positivePart k D s.val.val,
  positive_no_empty k D _,(weight_positive k D _).trans s.property,
  (card_positive_le k D _).trans_eq s.val.property⟩
def pad {N:ℕ} (s:Fock k D N):Label N k D:=by
  let t:=Multiset.replicate (N-s.val.card) (emptyRow k D)+s.val
  refine ⟨⟨t,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate,Nat.sub_add_cancel s.property.2.2]
  · change weightHom k D t=D
    rw [map_add,weight_empty_replicate,zero_add]
    exact s.property.2.1
theorem pad_strip {N:ℕ} (s:Label N k D):pad k D (strip k D s)=s:=by
  apply Subtype.ext
  apply Subtype.ext
  have E:=congrArg Multiset.card (partition_rows k D s.val.val)
  rw [Multiset.card_add,s.val.property] at E
  have H:N-(positivePart k D s.val.val).card=(emptyPart k D s.val.val).card:=by omega
  change Multiset.replicate (N-(positivePart k D s.val.val).card) (emptyRow k D)+
    positivePart k D s.val.val=s.val.val
  rw [H,←emptyPart_replicate,add_comm,partition_rows]
theorem strip_pad {N:ℕ} (s:Fock k D N):strip k D (pad k D s)=s:=by
  apply Subtype.ext
  change positivePart k D (Multiset.replicate (N-s.val.card) (emptyRow k D)+s.val)=s.val
  rw [positivePart,Multiset.filter_add]
  have A:(Multiset.replicate (N-s.val.card) (emptyRow k D)).filter
      (fun r=>r≠emptyRow k D)=0:=by
    apply Multiset.filter_eq_nil.mpr
    intro r hr
    rw [Multiset.eq_of_mem_replicate hr]
    simp
  have B:s.val.filter (fun r=>r≠emptyRow k D)=s.val:=by
    apply Multiset.filter_eq_self.mpr
    intro r hr E
    exact s.property.1 (E ▸ hr)
  rw [A,B,zero_add]
def actual_fock_equiv (N:ℕ):Label N k D≃Fock k D N where
  toFun:=strip k D
  invFun:=pad k D
  left_inv:=pad_strip k D
  right_inv:=strip_pad k D
instance fockFintype (N:ℕ):Fintype (Fock k D N):=Fintype.ofEquiv (Label N k D) (actual_fock_equiv k D N)
theorem actual_finite_fock_count (N:ℕ) [NeZero k]:
    Module.finrank ℂ (sector N k D)=Fintype.card (Fock k D N):=by
  rw [actual_hilbert_coefficient]
  exact Fintype.card_congr (actual_fock_equiv k D N)
abbrev StableFock (k J:ℕ):={s:Multiset (RowAlphabet k (k*J))//
  emptyRow k (k*J)∉s ∧ weightHom k (k*J) s=k*J}
theorem stable_particle_bound (J:ℕ) [NeZero k] (s:StableFock k J):s.val.card≤J:=by
  have E:=nonempty_multiset_weight k (k*J) (Nat.pos_of_ne_zero (NeZero.ne k)) s.val s.property.1
  rw [s.property.2] at E
  exact Nat.le_of_mul_le_mul_left E (Nat.pos_of_ne_zero (NeZero.ne k))
def stable_fock_equiv (N J:ℕ) [NeZero k] (H:J≤N):Fock k (k*J) N≃StableFock k J where
  toFun s:=⟨s.val,s.property.1,s.property.2.1⟩
  invFun s:=⟨s.val,s.property.1,s.property.2,(stable_particle_bound k J s).trans H⟩
  left_inv s:=Subtype.ext rfl
  right_inv s:=Subtype.ext rfl
def actual_stable_labels (N J:ℕ) [NeZero k] (H:J≤N):Label N k (k*J)≃StableFock k J:=
  (actual_fock_equiv k (k*J) N).trans (stable_fock_equiv k N J H)
instance stableFockFintype (J:ℕ) [NeZero k]:Fintype (StableFock k J):=
  Fintype.ofEquiv (Label J k (k*J)) (actual_stable_labels k J J le_rfl)
theorem exact_stable_fock_count (N J:ℕ) [NeZero k] (H:J≤N):
    Module.finrank ℂ (sector N k (k*J))=Fintype.card (StableFock k J):=by
  rw [actual_hilbert_coefficient]
  exact Fintype.card_congr (actual_stable_labels k N J H)
end AdS4CFT3.D4FluxActualProtectedFockDictionary
#print axioms AdS4CFT3.D4FluxActualProtectedFockDictionary.actual_fock_equiv
#print axioms AdS4CFT3.D4FluxActualProtectedFockDictionary.exact_stable_fock_count
