import AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis
import AdS4CFT3.D4FluxActualProtectedFockDictionary

/-! # Exact finite-rank signed chiral Fock labels including neutral mesons

Restrict the actual finite degree level-one Weyl bag to the
signed Gauss condition; remove empty rows as in the checked
finite-N positive-row bijection, but retain the signed charge
of every nonempty row. Empty rows have zero signed charge even
when their multiplicity is nonzero. This yields a complete
actual finite-N basis label dictionary preserving total matter
degree, total signed Hopf charge, and the cardinality bound.
It includes positive, negative and neutral nonempty rows. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedFockLabels
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet Label)
open D4FluxActualABJMChiralSignedOrbitSector (SignedLabel labelAllowed labelCharge signedSector)
open D4FluxActualABJMChiralSignedCoefficientBasis (actual_signed_rank)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight signed_zero countA countB weight_split)
open D4FluxActualProtectedFockDictionary (Fock strip pad strip_pad pad_strip positivePart emptyPart partition_rows emptyPart_replicate)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow row_nonempty_positive)
open D4FluxActualMultiflavorResidualRing (weight)
local instance (D:ℕ):DecidableEq (RowAlphabet 1 D):=Classical.decEq _
variable (k D:ℕ) (Q:ℤ)
def signedBagCharge (s:Multiset (RowAlphabet 1 D)):ℤ:=(s.map (fun r=>signedWeight r.val)).sum
def valid (s:Multiset (RowAlphabet 1 D)):Prop:=
  (∀r∈s,(k:ℤ)∣signedWeight r.val)∧signedBagCharge D s=Q
abbrev SignedFock (N:ℕ):={s:Fock 1 D N//valid k D Q s.val}
theorem empty_signed_weight:signedWeight (emptyRow 1 D).val=0:=signed_zero
theorem empty_signed_charge (n:ℕ):signedBagCharge D (Multiset.replicate n (emptyRow 1 D))=0:=by
  rw [signedBagCharge,Multiset.map_replicate,Multiset.sum_replicate,empty_signed_weight]
  simp
theorem empty_valid (r:RowAlphabet 1 D) (h:r=emptyRow 1 D):(k:ℤ)∣signedWeight r.val:=by
  rw [h,empty_signed_weight]
  exact dvd_zero _
theorem charge_add (s t:Multiset (RowAlphabet 1 D)):
    signedBagCharge D (s+t)=signedBagCharge D s+signedBagCharge D t:=by
  simp [signedBagCharge,Multiset.map_add,Multiset.sum_add]
theorem charge_positive (s:Multiset (RowAlphabet 1 D)):
    signedBagCharge D (positivePart 1 D s)=signedBagCharge D s:=by
  have E:=congrArg (signedBagCharge D) (partition_rows 1 D s)
  rw [charge_add,emptyPart_replicate,empty_signed_charge,add_zero] at E
  exact E
theorem valid_strip {N:ℕ} (s:Label N 1 D):
    labelAllowed k Q s↔valid k D Q (strip 1 D s).val:=by
  change ((∀r∈s.val.val,(k:ℤ)∣signedWeight r.val)∧signedBagCharge D s.val.val=Q)↔
    ((∀r∈positivePart 1 D s.val.val,(k:ℤ)∣signedWeight r.val)∧
      signedBagCharge D (positivePart 1 D s.val.val)=Q)
  rw [charge_positive]
  constructor
  · rintro ⟨H,C⟩
    exact ⟨fun r hr=>H r (Multiset.mem_filter.mp hr).1,C⟩
  · rintro ⟨H,C⟩
    refine ⟨?_,C⟩
    intro r hr
    by_cases E:r=emptyRow 1 D
    · exact empty_valid k D r E
    · exact H r (Multiset.mem_filter.mpr ⟨hr,E⟩)
def exact_signed_fock (N:ℕ):SignedLabel N k D Q≃SignedFock k D Q N where
  toFun s:=⟨strip 1 D s.val,(valid_strip k D Q s.val).mp s.property⟩
  invFun f:=⟨pad 1 D f.val,(valid_strip k D Q _).mpr (by rw [strip_pad];exact f.property)⟩
  left_inv s:=Subtype.ext (pad_strip 1 D s.val)
  right_inv f:=Subtype.ext (strip_pad 1 D f.val)
instance (N:ℕ):Fintype (SignedFock k D Q N):=Fintype.ofEquiv _ (exact_signed_fock k D Q N)
theorem actual_signed_Fock_count (N:ℕ):
    Module.finrank ℂ (signedSector N k D Q)=Fintype.card (SignedFock k D Q N):=by
  rw [actual_signed_rank]
  exact Fintype.card_congr (exact_signed_fock k D Q N)
theorem nonempty_signed_minimum {r:RowAlphabet 1 D} (hk:2≤k)
    (hr:r≠emptyRow 1 D) (hq:(k:ℤ)∣signedWeight r.val):2≤weight r.val:=by
  have P:=row_nonempty_positive 1 D r hr
  by_contra! H
  have E:weight r.val=1:=by omega
  rw [weight_split] at E
  unfold signedWeight at hq
  obtain ⟨m,hm⟩:=hq
  have T:(k:ℤ)≥2:=by exact_mod_cast hk
  by_cases J:0≤m
  · by_cases M:m=0
    · rw [M,mul_zero] at hm;omega
    · have W:(2:ℤ)≤(k:ℤ)*m:=by
        have P:1≤m:=by omega
        have E:=mul_le_mul T P (by norm_num : (0:ℤ)≤1) (by omega : (0:ℤ)≤k)
        simpa using E
      omega
  · have W:(k:ℤ)*m≤ -2:=by
      have E:=mul_le_mul_of_nonneg_left (show m≤ -1 by omega) (show (0:ℤ)≤k by omega)
      linarith
    omega
theorem multiset_minimum (t:Multiset (RowAlphabet 1 D)) (H:∀r∈t,2≤weight r.val):
    2*t.card≤(t.map (fun r=>weight r.val)).sum:=by
  induction t using Multiset.induction_on with
  | empty=>simp
  | cons r t IH=>
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
    have A:=H r (by simp)
    have B:=IH (fun j hj=>H j (by simp [hj]))
    omega
theorem signed_particle_bound (N:ℕ) (hk:2≤k) (s:SignedFock k D Q N):2*s.val.val.card≤D:=by
  have E:∀r∈s.val.val,2≤weight r.val:=fun r hr=>
    nonempty_signed_minimum k D hk (fun H=>s.val.property.1 (H▸hr)) (s.property.1 r hr)
  have H:(s.val.val.map (fun r=>weight r.val)).sum=D:=s.val.property.2.1
  have L:=multiset_minimum D s.val.val E
  rwa [H] at L
end AdS4CFT3.D4FluxActualABJMChiralSignedFockLabels
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedFockLabels.actual_signed_Fock_count
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedFockLabels.signed_particle_bound
