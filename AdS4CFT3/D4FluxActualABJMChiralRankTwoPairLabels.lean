import AdS4CFT3.D4FluxActualABJMChiralTwoColorOrbitCount
import AdS4CFT3.D4FluxActualABJMChiralRowBidegreeCount

/-! # Actual rank-two signed chiral labels in ordered and coincident form

For a fixed total A,B occupation (a,b), the actual physical
two-color sector has matter grade a+b and signed Hopf charge
a−b. Its true coefficient label set is exactly the allowed
symmetric square of row labels. Ordered lifts are precisely
pairs of genuine row occupations with the two separate
totals and per-row signed Gauss divisibility. Coincident lifts
are precisely one row whose doubled occupations have those
totals. No unphysical color permutation multiplicity is
inserted for repeated row charges. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralRankTwoPairLabels
open scoped Classical
open D4FluxActualMultiflavorResidualRing (Row weight)
open D4FluxActualABJMChiralSignedRowSelection (countA countB signedWeight weight_split)
open D4FluxActualABJMChiralSignedOrbitSector (SignedLabel labelAllowed labelCharge)
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet bagWeight Label)
open D4FluxActualABJMChiralTwoColorOrbitCount (Unordered Ordered diagRows exact_two_color_orbit_count)
abbrev Alphabet (D:ℕ):=RowAlphabet 1 D
def goodSym (k D:ℕ) (Q:ℤ) (z:Sym2 (Alphabet D)):Prop:=
  bagWeight (Sym2.equivSym _ z)=D ∧
    (∀r∈(Sym2.equivSym _ z).val,(k:ℤ)∣signedWeight r.val)∧
    ((Sym2.equivSym _ z).val.map (fun r=>signedWeight r.val)).sum=Q
def actual_label_equiv (k D:ℕ) (Q:ℤ):SignedLabel 2 k D Q≃Unordered (goodSym k D Q) where
  toFun s:=⟨(Sym2.equivSym _).symm s.val.val,by
    unfold goodSym
    rw [Equiv.apply_symm_apply]
    exact ⟨s.val.property,s.property⟩⟩
  invFun z:=⟨⟨Sym2.equivSym _ z.val,z.property.1⟩,z.property.2⟩
  left_inv s:=by apply Subtype.ext;apply Subtype.ext;exact Equiv.apply_symm_apply _ _
  right_inv z:=Subtype.ext (Equiv.symm_apply_apply _ _)
theorem equiv_sym_mk (r s:Alphabet D):(Sym2.equivSym _ (Sym2.mk r s)).val=({r,s}:Multiset (Alphabet D)):=rfl
theorem good_pair_iff (k D:ℕ) (Q:ℤ) (r s:Alphabet D):
    goodSym k D Q (Sym2.mk r s)↔weight r.val+weight s.val=D∧
      (k:ℤ)∣signedWeight r.val∧(k:ℤ)∣signedWeight s.val∧signedWeight r.val+signedWeight s.val=Q:=by
  unfold goodSym bagWeight
  rw [equiv_sym_mk]
  simp [and_assoc]
abbrev OrderedAB (k a b:ℕ):={z:Row×Row//countA z.1+countA z.2=a∧countB z.1+countB z.2=b∧
  (k:ℤ)∣signedWeight z.1∧(k:ℤ)∣signedWeight z.2}
abbrev DiagAB (k a b:ℕ):={r:Row//2*countA r=a∧2*countB r=b∧(k:ℤ)∣signedWeight r}
theorem ordered_iff_AB (k a b:ℕ) (r s:Alphabet (a+b)):
    goodSym k (a+b) ((a:ℤ)-b) (Sym2.mk r s)↔
      countA r.val+countA s.val=a∧countB r.val+countB s.val=b∧
      (k:ℤ)∣signedWeight r.val∧(k:ℤ)∣signedWeight s.val:=by
  rw [good_pair_iff,weight_split r.val,weight_split s.val]
  unfold signedWeight
  constructor
  · rintro ⟨E,R,S,T⟩
    exact ⟨by omega,by omega,R,S⟩
  · rintro ⟨E,T,R,S⟩
    exact ⟨by omega,R,S,by omega⟩
def toOrderedAB (k a b:ℕ) (z:Ordered (goodSym k (a+b) ((a:ℤ)-b))):OrderedAB k a b:=
  ⟨(z.val.1.val,z.val.2.val),(ordered_iff_AB k a b _ _).mp z.property⟩
def fromOrderedAB (k a b:ℕ) (z:OrderedAB k a b):Ordered (goodSym k (a+b) ((a:ℤ)-b)):=by
  have E:=z.property.1
  have F:=z.property.2.1
  let r:Alphabet (a+b):=⟨z.val.1,one_dvd _,by rw [weight_split];omega⟩
  let s:Alphabet (a+b):=⟨z.val.2,one_dvd _,by rw [weight_split];omega⟩
  exact ⟨(r,s),(ordered_iff_AB k a b r s).mpr z.property⟩
def actual_ordered_equiv (k a b:ℕ):Ordered (goodSym k (a+b) ((a:ℤ)-b))≃OrderedAB k a b where
  toFun:=toOrderedAB k a b
  invFun:=fromOrderedAB k a b
  left_inv z:=by apply Subtype.ext;apply Prod.ext <;>apply Subtype.ext <;>rfl
  right_inv z:=Subtype.ext rfl
theorem diag_iff_AB (k a b:ℕ) (r:Alphabet (a+b)):
    goodSym k (a+b) ((a:ℤ)-b) (Sym2.diag r)↔
      2*countA r.val=a∧2*countB r.val=b∧(k:ℤ)∣signedWeight r.val:=by
  change goodSym k (a+b) ((a:ℤ)-b) (Sym2.mk r r)↔_
  rw [ordered_iff_AB]
  constructor
  · rintro ⟨A,B,C,_⟩
    exact ⟨by omega,by omega,C⟩
  · rintro ⟨A,B,C⟩
    exact ⟨by omega,by omega,C,C⟩
def actual_diag_equiv (k a b:ℕ):diagRows (goodSym k (a+b) ((a:ℤ)-b))≃DiagAB k a b where
  toFun r:=⟨r.val.val,(diag_iff_AB k a b _).mp r.property⟩
  invFun r:=by
    have E:=r.property.1
    have F:=r.property.2.1
    let s:Alphabet (a+b):=⟨r.val,one_dvd _,by rw [weight_split];omega⟩
    exact ⟨s,(diag_iff_AB k a b s).mpr r.property⟩
  left_inv r:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv r:=Subtype.ext rfl
theorem exact_two_color_AB_count (k a b:ℕ):
    2*Nat.card (SignedLabel 2 k (a+b) ((a:ℤ)-b))=
      Nat.card (OrderedAB k a b)+Nat.card (DiagAB k a b):=by
  rw [Nat.card_congr (actual_label_equiv k (a+b) ((a:ℤ)-b)),
    ←Nat.card_congr (actual_ordered_equiv k a b),←Nat.card_congr (actual_diag_equiv k a b)]
  simp_rw [Nat.card_eq_fintype_card]
  exact exact_two_color_orbit_count _
end AdS4CFT3.D4FluxActualABJMChiralRankTwoPairLabels
#print axioms AdS4CFT3.D4FluxActualABJMChiralRankTwoPairLabels.exact_two_color_AB_count
