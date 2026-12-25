import AdS4CFT3.TwistedFlavorDoubleCoverHandle
import AdS4CFT3.TwistedFlavorFullCenterAction
/-! # Classifying holonomies fixed by the order-two physical center
The simultaneous rotation is a Weyl stabilizer, not equality of ordered
arrays. We construct an actual color permutation at each node putting
the nonzero spectrum in ± pairs. A lexicographic half-plane chooses a
representative even when every real part vanishes. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def inHalf (z:ℂ):Prop:=0<z.re ∨ (z.re=0 ∧ 0<z.im)
theorem negate_half {z:ℂ}(nz:z≠0):inHalf (-z) ↔ ¬inHalf z:=by
  have n:z.re≠0 ∨ z.im≠0:=by
    by_contra! e;apply nz;exact Complex.ext (by simpa using e.1) (by simpa using e.2)
  unfold inHalf;simp only [Complex.neg_re,Complex.neg_im,neg_eq_zero,Left.neg_pos_iff]
  rcases lt_trichotomy z.re 0 with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · rcases lt_trichotomy z.im 0 with b|b|b
    · simp [h,b,b.ne,not_lt.mpr b.le]
    · exact False.elim (n.elim (fun f=>f h) (fun f=>f b))
    · simp [h,b,not_lt.mpr b.le]
  · simp [h,h.ne',not_lt.mpr h.le]

theorem signed_reordering {m:ℕ}(x:Fin (m+m)→ℂ)(nz:∀i,x i≠0)
    (flip:Equiv.Perm (Fin (m+m)))(pair:∀i,x (flip i)= -x i):
    ∃a:Fin m→ℂ,∃g:Equiv.Perm (Fin (m+m)),∀i,x (g i)=sheets a i:=by
  classical
  let P:=fun i=>inHalf (x i)
  have switch(i:Fin (m+m)):P (flip i)↔¬P i:=by change inHalf (x (flip i))↔_;rw [pair,negate_half (nz i)]
  let swap:{i//P i}≃{i//¬P i}:=
    {toFun:=fun i=>⟨flip i,fun p=>(switch _).mp p i.property⟩
     invFun:=fun j=>⟨flip.symm j,by
       by_contra bad;have go: P (flip (flip.symm j)):=(switch _).mpr bad
       exact j.property (by simpa using go)⟩
     left_inv:=fun i=>Subtype.ext (flip.symm_apply_apply i)
     right_inv:=fun j=>Subtype.ext (flip.apply_symm_apply j)}
  let join:({i//P i}⊕{i//¬P i})≃Fin (m+m):=Equiv.sumCompl P
  have card:=Fintype.card_congr join
  rw [Fintype.card_sum,Fintype.card_fin,←Fintype.card_congr swap] at card
  have half:Fintype.card {i//P i}=m:=by omega
  let t:Fin m≃{i//P i}:=(Fintype.equivFinOfCardEq half).symm
  let g:Equiv.Perm (Fin (m+m)):=(@finSumFinEquiv m m).symm.trans ((Equiv.sumCongr t (t.trans swap)).trans join)
  let a:=fun i=>x (t i).val
  refine ⟨a,g,fun i=>Fin.addCases (fun i=>?_) (fun i=>?_) i⟩
  · simp only [g,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,
      Sum.map_inl,join,Equiv.sumCompl_apply_inl,sheets,Fin.addCases_left,a]
  · simp only [g,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,
      Sum.map_inr,join,Equiv.sumCompl_apply_inr,sheets,Fin.addCases_right,a,swap]
    exact pair _

def minusCenter (k:ℕ):rootsOfUnity (2*k) ℂ:=⟨(-1:ℂˣ),by
  change (-1:ℂˣ)^(2*k)=1;rw [pow_mul];norm_num⟩
theorem minus_center_value (k:ℕ):((minusCenter k).val:ℂ)= -1:=rfl

theorem fixed_has_sheets {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀i,Y i≠0)
    (q:Orbit (m+m) (2*k) τ Y)(fixed:centerAt (minusCenter k) q=q):
    ∃z:Point m,∃g:Weyl (m+m),act g (rep q)=liftPoint z:=by
  obtain ⟨p,E⟩:=center_rep (minusCenter k) q
  rw [fixed] at E
  have data:=true_domain (by omega:0<2*k) yn (rep_spec q).1 (rep_spec q).2.1
  let x:=rep q∘low;let y:=rep q∘high
  have pl(i:Fin (m+m)):x (p.1 i)= -x i:=by
    have e:=congrFun E (low i)
    change (minusCenter k).val.val*x (p.1 i)=x i at e
    rw [minus_center_value,neg_one_mul] at e;linear_combination -e
  have ph(i:Fin (m+m)):y (p.2 i)= -y i:=by
    have e:=congrFun E (high i)
    change (minusCenter k).val.val*y (p.2 i)=y i at e
    rw [minus_center_value,neg_one_mul] at e;linear_combination -e
  obtain ⟨a,g,L⟩:=signed_reordering x (fun i=>data.1 (low i)) p.1 pl
  obtain ⟨b,v,H⟩:=signed_reordering y (fun i=>data.1 (high i)) p.2 ph
  let z:Point m:=Sum.elim a b
  refine ⟨z,(g,v),?_⟩
  funext u;cases u with
  | inl i=>exact L i
  | inr i=>exact H i

def exchangeSheets (m:ℕ):Equiv.Perm (Fin (m+m)):=
  (@finSumFinEquiv m m).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
theorem exchange_negates {m:ℕ}(a:Fin m→ℂ)(i:Fin (m+m)):sheets a (exchangeSheets m i)= -sheets a i:=by
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
    simp only [exchangeSheets,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumComm_apply,Sum.swap_inl,Sum.swap_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      sheets,Fin.addCases_left,Fin.addCases_right,neg_neg]

theorem exchange_is_center {m:ℕ}(z:Point m):
    act (exchangeSheets m,exchangeSheets m) (liftPoint z)=dilate (-1) (liftPoint z):=by
  funext u;cases u with
  | inl i=>exact (exchange_negates _ i).trans (neg_one_mul _).symm
  | inr i=>exact (exchange_negates _ i).trans (neg_one_mul _).symm

#print axioms fixed_has_sheets
#print axioms exchange_is_center
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

