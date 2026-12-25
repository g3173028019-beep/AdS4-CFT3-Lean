import AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades

/-! # Exact signed chiral row bidegree multiplicity

A literal four-flavor nonnegative row with a A-occupations
and b B-occupations is uniquely indexed by its first A
occupation (0,...,a) and first B occupation (0,...,b).
Thus the true signed row shell has (a+1)(b+1) labels.
Total D=a+b, physical Hopf charge Q=a−b, and allowed
k-divisibility of Q are simultaneous independent tests.
This is the actual two-doublet chiral branch, not the
same-orientation four-holomorphic shell binomial count. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralRowBidegreeCount
open D4FluxActualMultiflavorResidualRing (Row weight)
open D4FluxActualABJMChiralSignedRowSelection (countA countB signedWeight weight_split)
abbrev RowAB (a b:ℕ):={r:Row//countA r=a∧countB r=b}
def rowABEquiv (a b:ℕ):RowAB a b≃Fin (a+1)×Fin (b+1) where
  toFun r:=⟨⟨r.val 0,by have H:=r.property.1;unfold countA at H;omega⟩,
    ⟨r.val 2,by have H:=r.property.2;unfold countB at H;omega⟩⟩
  invFun p:=⟨![p.1.val,a-p.1.val,p.2.val,b-p.2.val],by
    have A:=p.1.isLt
    have B:=p.2.isLt
    constructor <;>simp [countA,countB] <;>omega⟩
  left_inv r:=by
    apply Subtype.ext
    funext i
    have A:=r.property.1
    have B:=r.property.2
    unfold countA at A
    unfold countB at B
    fin_cases i <;>simp <;>omega
  right_inv p:=by apply Prod.ext <;>apply Fin.ext <;>rfl
instance (a b:ℕ):Fintype (RowAB a b):=Fintype.ofEquiv _ (rowABEquiv a b).symm
theorem exact_row_bidegree_count (a b:ℕ):Fintype.card (RowAB a b)=(a+1)*(b+1):=by
  rw [Fintype.card_congr (rowABEquiv a b),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
abbrev SignedRowShell (d:ℕ) (q:ℤ):={r:Row//weight r=d∧signedWeight r=q}
def shellABEquiv (a b:ℕ):SignedRowShell (a+b) ((a:ℤ)-b)≃RowAB a b where
  toFun r:=⟨r.val,by
    have A:=r.property.1
    rw [weight_split] at A
    have B:=r.property.2
    unfold signedWeight at B
    omega⟩
  invFun r:=⟨r.val,by rw [weight_split,signedWeight,r.property.1,r.property.2];exact ⟨rfl,rfl⟩⟩
  left_inv r:=Subtype.ext rfl
  right_inv r:=Subtype.ext rfl
theorem exact_signed_shell_card (a b:ℕ):
    Nat.card (SignedRowShell (a+b) ((a:ℤ)-b))=(a+1)*(b+1):=by
  rw [Nat.card_congr (shellABEquiv a b),Nat.card_eq_fintype_card,exact_row_bidegree_count]
theorem impossible_signed_shell {d:ℕ} {q:ℤ}
    (h:¬∃a b:ℕ,a+b=d∧(a:ℤ)-b=q):IsEmpty (SignedRowShell d q):=by
  constructor
  intro r
  apply h
  exact ⟨countA r.val,countB r.val,(weight_split r.val).symm.trans r.property.1,r.property.2⟩
theorem shell_allowed {k a b:ℕ} (r:SignedRowShell (a+b) ((a:ℤ)-b)):
    (k:ℤ)∣signedWeight r.val↔(k:ℤ)∣(a:ℤ)-b:=by rw [r.property.2]
end AdS4CFT3.D4FluxActualABJMChiralRowBidegreeCount
#print axioms AdS4CFT3.D4FluxActualABJMChiralRowBidegreeCount.exact_signed_shell_card
