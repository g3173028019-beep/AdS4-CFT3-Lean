import AdS4CFT3.SingletonScalarSymbol
/-! The free tensor scalar symbol reaches *every* biform. A constructive
induction removes one nonzero holomorphic/dual occupation at a time.
Restricting to inverse images of harmonic biforms thus compares actual
spaces, beyond comparing selected highest lines. -/
noncomputable section
namespace AdS4CFT3.SingletonScalarRange
open SingletonKets SingletonBosons SingletonFermions SingletonTensorStates SingletonScalarSymbol
open GradedKetModel KetTensor ABJM MvPolynomial

def degree : List Bool→ℕ×ℕ
  | []=>(0,0)
  | b::w=>biWeight (slot b 0)+degree w
private theorem countDegree (w:List Bool):degree w=(w.count false,w.count true):=by
  induction w with
  | nil=>rfl
  | cons b xs ih=>cases b <;> simp [degree,ih,slot,biWeight,List.count_cons,Nat.add_comm]
theorem word_degree (p q:ℕ):degree (word p q)=(p,q):=by rw [countDegree];simp [word,List.count_replicate]

theorem single_mem (b:Bool) (x:L S) : (singleSymbol b x).IsWeightedHomogeneous biWeight (biWeight (slot b 0)) := by
  unfold singleSymbol;split_ifs
  · apply Submodule.sum_mem (weightedHomogeneousSubmodule ℂ biWeight (biWeight (slot b 0)))
    intro j _;split_ifs
    · apply Submodule.smul_mem;cases b <;> exact isWeightedHomogeneous_X ℂ biWeight _
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem (weightedHomogeneousSubmodule ℂ biWeight (biWeight (slot b 0)))

theorem word_mem (w:List Bool) (x:Labels w) : (wordSymbol w x).IsWeightedHomogeneous biWeight (degree w) := by
  induction w with
  | nil=>exact isWeightedHomogeneous_one _ _
  | cons b xs ih=>exact (single_mem b x.1).mul (ih x.2)

theorem symbol_mem (w:List Bool) (v:Ket (Labels w)) : symbol w v∈weightedHomogeneousSubmodule ℂ biWeight (degree w) := by
  induction v using Finsupp.induction_linear with
  | zero=>rw [map_zero];exact Submodule.zero_mem _
  | add x y hx hy=>rw [map_add];exact Submodule.add_mem _ hx hy
  | single i c=>rw [single_as,map_smul];apply Submodule.smul_mem;change fromKet _ (ket i)∈_;rw [fromKet_apply];exact word_mem w i

private theorem has_hol (d:MixedIndex→₀ℕ) (h:0<(Finsupp.weight biWeight d).1) : ∃ j,0<d (.inl j) := by
  by_contra! hn
  have hx:(splitExponent d).1=0:=by ext j;change d (.inl j)=0;exact Nat.eq_zero_of_le_zero (hn j)
  rw [biWeight_eq,hx] at h;simp at h
private theorem has_dual (d:MixedIndex→₀ℕ) (h:0<(Finsupp.weight biWeight d).2) : ∃ j,0<d (.inr j) := by
  by_contra! hn
  have hx:(splitExponent d).2=0:=by ext j;change d (.inr j)=0;exact Nat.eq_zero_of_le_zero (hn j)
  rw [biWeight_eq,hx] at h;simp at h

private theorem peel (d:MixedIndex→₀ℕ) (z:MixedIndex) (hz:0<d z) :
    ∃ t,Finsupp.single z 1+t=d ∧ biWeight z+Finsupp.weight biWeight t=Finsupp.weight biWeight d := by
  have le:Finsupp.single z 1≤d:=by intro i;by_cases e:i=z <;> simp [Finsupp.single_apply,e,eq_comm] <;> omega
  use d-Finsupp.single z 1;have e:Finsupp.single z 1+(d-Finsupp.single z 1)=d:=add_tsub_cancel_of_le le
  refine ⟨e,?_⟩;have r:=congrArg (Finsupp.weight biWeight) e;simpa [Finsupp.weight_single] using r

private theorem prepend (b:Bool) (w:List Bool) (d:MixedIndex→₀ℕ) (j:Fin 4)
    (hv:∃ v:Ket (Labels w),symbol w v=monomial d 1):
    ∃ v:Ket (Labels (b::w)),symbol (b::w) v=monomial (Finsupp.single (slot b j) 1+d) 1 := by
  obtain ⟨v,eq⟩:=hv;refine ⟨pure (scalarKet b 0 0 j) v,?_⟩
  rw [on_pure,letter_on,if_pos ⟨rfl,rfl,rfl⟩,eq];simp [MvPolynomial.X,monomial_mul]

theorem monomial_preimage (p q:ℕ) (d:MixedIndex→₀ℕ) (hd:Finsupp.weight biWeight d=(p,q)) :
    ∃ v:Ket (Labels (word p q)),symbol (word p q) v=monomial d 1 := by
  induction p generalizing d with
  | zero=>
    induction q generalizing d with
    | zero=>
      have hh:=biWeight_eq d;rw [hd,Prod.mk.injEq] at hh
      have z:splitExponent d=0:=Prod.ext ((Finsupp.degree_eq_zero_iff _).mp hh.1.symm) ((Finsupp.degree_eq_zero_iff _).mp hh.2.symm)
      have dz:d=0:=splitExponent.injective (z.trans (map_zero splitExponent).symm)
      subst d;rw [show word 0 0=[] by rfl];refine ⟨ket (idx []),?_⟩;change fromKet (wordSymbol []) (ket (idx []))=_;rw [fromKet_apply];simp [wordSymbol]
    | succ q ih=>
      obtain ⟨j,hj⟩:=has_dual d (by rw [hd];exact Nat.zero_lt_succ _)
      obtain ⟨t,ht,hw⟩:=peel d (.inr j) hj
      rw [hd] at hw;have htq:Finsupp.weight biWeight t=(0,q):=by
        have e₁:=congrArg Prod.fst hw;have e₂:=congrArg Prod.snd hw
        apply Prod.ext <;> simp [biWeight] at e₁ e₂ ⊢ <;> omega
      have prep:=prepend true (word 0 q) t j (ih t htq)
      rw [show word 0 (q+1)=true::word 0 q by simp [word,List.replicate_succ],←ht];exact prep
  | succ p ih=>
    obtain ⟨j,hj⟩:=has_hol d (by rw [hd];exact Nat.zero_lt_succ _)
    obtain ⟨t,ht,hw⟩:=peel d (.inl j) hj
    rw [hd] at hw;have htp:Finsupp.weight biWeight t=(p,q):=by
      have e₁:=congrArg Prod.fst hw;have e₂:=congrArg Prod.snd hw
      apply Prod.ext <;> simp [biWeight] at e₁ e₂ ⊢ <;> omega
    have prep:=prepend false (word p q) t j (ih t htp)
    rw [show word (p+1) q=false::word p q by simp [word,List.replicate_succ],←ht];exact prep

theorem range_eq (p q:ℕ) : LinearMap.range (symbol (word p q))=biSpace p q := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩;have hh:=symbol_mem (word p q) v;rw [word_degree] at hh;exact hh
  · intro f hf
    rw [MvPolynomial.as_sum f];apply Submodule.sum_mem;intro d hd
    have hw:Finsupp.weight biWeight d=(p,q):=hf (MvPolynomial.mem_support_iff.mp hd)
    obtain ⟨v,hv⟩:=monomial_preimage p q d hw
    refine ⟨f.coeff d • v,?_⟩;rw [map_smul,hv];simp [MvPolynomial.smul_monomial]

def reduction (p q:ℕ):Ket (Labels (word p q))→ₗ[ℂ]biSpace p q:=(symbol (word p q)).codRestrict _ (fun v=>by
  have m:=symbol_mem (word p q) v;rw [word_degree] at m;exact m)
theorem onto (p q:ℕ):Function.Surjective (reduction p q):=by
  intro x;have hx:x.val∈LinearMap.range (symbol (word p q)):=by rw [range_eq];exact x.property
  obtain ⟨v,hv⟩:=hx;exact ⟨v,Subtype.ext hv⟩

end AdS4CFT3.SingletonScalarRange
#print axioms AdS4CFT3.SingletonScalarRange.onto
