import AdS4CFT3.D4FluxActualABJMChiralRankTwoPairLabels

/-! # Exact all-occupation rank-two ordered and coincident chiral counts

For two ordered colors, split A total a and B total b by
choosing first-row totals i≤a,j≤b. The two independent
actual row alphabets then have dimensions
(i+1)(j+1)(a−i+1)(b−j+1), provided both signed Gauss
divisibility tests hold. Coincident rows exist exactly
when both totals are even and the halved row has allowed
signed charge. This derives a finite explicit all-k formula
for the actual rank-two coefficient basis count. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralRankTwoExplicitCount
open scoped Classical
open D4FluxActualABJMChiralRankTwoPairLabels (OrderedAB DiagAB)
open D4FluxActualABJMChiralRowBidegreeCount (RowAB exact_row_bidegree_count)
open D4FluxActualABJMChiralSignedRowSelection (countA countB signedWeight)
variable (k a b:ℕ)
def splitAllowed (p:Fin (a+1)×Fin (b+1)):Prop:=
  (k:ℤ)∣(p.1.val:ℤ)-p.2.val∧(k:ℤ)∣((a-p.1.val:ℕ):ℤ)-(b-p.2.val:ℕ)
abbrev Split (k a b:ℕ):={p:Fin (a+1)×Fin (b+1)//splitAllowed k a b p}
instance : Fintype (Split k a b):=Fintype.ofFinite _
abbrev SplitFiber (k a b:ℕ) (p:Split k a b):=
  RowAB p.val.1.val p.val.2.val×RowAB (a-p.val.1.val) (b-p.val.2.val)
def splitOf (z:OrderedAB k a b):Split k a b:=by
  have E:=z.property.1
  have F:=z.property.2.1
  let p:Fin (a+1)×Fin (b+1):=⟨⟨countA z.val.1,by omega⟩,⟨countB z.val.1,by omega⟩⟩
  refine ⟨p,z.property.2.2.1,?_⟩
  change (k:ℤ)∣((a-countA z.val.1:ℕ):ℤ)-(b-countB z.val.1:ℕ)
  have A:a-countA z.val.1=countA z.val.2:=by omega
  have B:b-countB z.val.1=countB z.val.2:=by omega
  rw [A,B]
  exact z.property.2.2.2
def splitPacking (z:OrderedAB k a b):Σp:Split k a b,SplitFiber k a b p:=
  ⟨splitOf k a b z,
    ⟨⟨z.val.1,⟨rfl,rfl⟩⟩,⟨z.val.2,by
      have E:=z.property.1
      have F:=z.property.2.1
      change countA z.val.2=a-countA z.val.1∧countB z.val.2=b-countB z.val.1
      omega⟩⟩⟩
def unsplit (p:Σp:Split k a b,SplitFiber k a b p):OrderedAB k a b:=by
  have H:=p.2.1.property
  have J:=p.2.2.property
  refine ⟨(p.2.1.val,p.2.2.val),?_,?_,?_,?_⟩
  · rw [H.1,J.1,Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.val.1.isLt)]
  · rw [H.2,J.2,Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.val.2.isLt)]
  · unfold signedWeight;rw [H.1,H.2];exact p.1.property.1
  · unfold signedWeight;rw [J.1,J.2];exact p.1.property.2
def exact_split_equiv:OrderedAB k a b≃Σp:Split k a b,SplitFiber k a b p:=
  (Equiv.ofBijective (unsplit k a b) (by
    constructor
    · rintro ⟨p,r,s⟩ ⟨q,u,v⟩ H
      have R:r.val=u.val:=congrArg (fun z:OrderedAB k a b=>z.val.1) H
      have S:s.val=v.val:=congrArg (fun z:OrderedAB k a b=>z.val.2) H
      have A:p.val.1.val=q.val.1.val:=r.property.1.symm.trans ((congrArg countA R).trans u.property.1)
      have B:p.val.2.val=q.val.2.val:=r.property.2.symm.trans ((congrArg countB R).trans u.property.2)
      have E:p=q:=Subtype.ext (Prod.ext (Fin.ext A) (Fin.ext B))
      subst q
      have R':r=u:=Subtype.ext R
      have S':s=v:=Subtype.ext S
      subst u;subst v;rfl
    · intro z
      exact ⟨splitPacking k a b z,Subtype.ext rfl⟩)).symm
def splitCount (p:Fin (a+1)×Fin (b+1)):ℕ:=
  ((p.1.val+1)*(p.2.val+1))*((a-p.1.val+1)*(b-p.2.val+1))
theorem exact_ordered_AB_count:
    Nat.card (OrderedAB k a b)=∑p:Fin (a+1)×Fin (b+1),if splitAllowed k a b p then splitCount a b p else 0:=by
  rw [Nat.card_congr (exact_split_equiv k a b),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [Fintype.card_prod,exact_row_bidegree_count]
  change (∑p:Split k a b,splitCount a b p.val)=_
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
def diagAllowed:Prop:=2*(a/2)=a∧2*(b/2)=b∧(k:ℤ)∣((a/2:ℕ):ℤ)-(b/2:ℕ)
def diag_equiv_if (h:diagAllowed k a b):DiagAB k a b≃RowAB (a/2) (b/2) where
  toFun r:=⟨r.val,by have A:=r.property.1;have B:=r.property.2.1;omega⟩
  invFun r:=⟨r.val,by
    rw [r.property.1,r.property.2,signedWeight,r.property.1,r.property.2]
    exact h⟩
  left_inv r:=Subtype.ext rfl
  right_inv r:=Subtype.ext rfl
theorem exact_diag_AB_count:
    Nat.card (DiagAB k a b)=if diagAllowed k a b then (a/2+1)*(b/2+1) else 0:=by
  by_cases H:diagAllowed k a b
  · rw [if_pos H,Nat.card_congr (diag_equiv_if k a b H),Nat.card_eq_fintype_card,exact_row_bidegree_count]
  · rw [if_neg H]
    have E:IsEmpty (DiagAB k a b):=⟨fun r=>H (by
      have A:=r.property.1
      have B:=r.property.2.1
      have C:countA r.val=a/2:=by omega
      have D:countB r.val=b/2:=by omega
      refine ⟨by omega,by omega,?_⟩
      have J:=r.property.2.2
      rwa [signedWeight,C,D] at J)⟩
    exact Nat.card_eq_zero.mpr (Or.inl E)
end AdS4CFT3.D4FluxActualABJMChiralRankTwoExplicitCount
#print axioms AdS4CFT3.D4FluxActualABJMChiralRankTwoExplicitCount.exact_ordered_AB_count
#print axioms AdS4CFT3.D4FluxActualABJMChiralRankTwoExplicitCount.exact_diag_AB_count
