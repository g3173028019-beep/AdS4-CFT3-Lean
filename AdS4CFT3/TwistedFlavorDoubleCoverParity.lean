import AdS4CFT3.TwistedFlavorDoubleCoverEdges
/-! # Exact even/odd decomposition of the physical logarithmic Jacobian
All four blocks below are fixed by the original two-node ABJM tangent,
not by a positivity or sparsity assumption. Two determinant-one block
row/column operations separate the sheets without commuting A and B. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical Matrix
open scoped Matrix
def sheetEquiv (m:ℕ):(Cartan m⊕Cartan m)≃Cartan (m+m):=
  (Equiv.sumSumSumComm (Fin m) (Fin m) (Fin m) (Fin m)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
theorem sheet_LL (m:ℕ)(i:Fin m):sheetEquiv m (.inl (low i))=low (i.castAdd m):=rfl
theorem sheet_LH (m:ℕ)(j:Fin m):sheetEquiv m (.inl (high j))=high (j.castAdd m):=rfl
theorem sheet_RL (m:ℕ)(i:Fin m):sheetEquiv m (.inr (low i))=low (i.natAdd m):=rfl
theorem sheet_RH (m:ℕ)(j:Fin m):sheetEquiv m (.inr (high j))=high (j.natAdd m):=rfl

def sameSheet {m:ℕ}(K:ℂ)(p n:Fin m→Fin m→ℂ):Matrix (Cartan m) (Cartan m) ℂ:=fun u v=>match u,v with
  | .inl i,.inl j=>if i=j then K-(∑t,(p i t+n i t)) else 0
  | .inr i,.inr j=>if i=j then K+(∑t,(p t i+n t i)) else 0
  | .inl i,.inr j=>p i j
  | .inr j,.inl i=> -p i j

def otherSheet {m:ℕ}(n:Fin m→Fin m→ℂ):Matrix (Cartan m) (Cartan m) ℂ:=fun u v=>match u,v with
  | .inl _,.inl _=>0
  | .inr _,.inr _=>0
  | .inl i,.inr j=>n i j
  | .inr j,.inl i=> -n i j

theorem parity_det {ι:Type*}[Fintype ι][DecidableEq ι](A B:Matrix ι ι ℂ):
    (fromBlocks A B B A).det=(A+B).det*(A-B).det:=by
  let U:Matrix (ι⊕ι) (ι⊕ι) ℂ:=fromBlocks (1:Matrix ι ι ℂ) 0 1 1
  let V:Matrix (ι⊕ι) (ι⊕ι) ℂ:=fromBlocks (1:Matrix ι ι ℂ) 0 (-1) 1
  have u:U.det=1:=by simp only [U,det_fromBlocks_zero₁₂,det_one,one_mul]
  have v:V.det=1:=by simp only [V,det_fromBlocks_zero₁₂,det_one,one_mul]
  have e:V*(fromBlocks A B B A)*U=fromBlocks (A+B) B 0 (A-B):=by
    simp only [U,V,fromBlocks_multiply,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero,Matrix.neg_mul]
    congr 1 <;>abel
  calc _=(V*(fromBlocks A B B A)*U).det:=by simp only [det_mul,v,u,one_mul,mul_one]
       _=_:=by rw [e,det_fromBlocks_zero₂₁]

private theorem distinct_sheets {m:ℕ}(i j:Fin m):i.castAdd m≠j.natAdd m:=by
  intro e;have h:=congrArg Fin.val e;change i.val=m+j.val at h;omega
private theorem same_top {m:ℕ}(i j:Fin m):i.castAdd m=j.castAdd m↔i=j:=by
  constructor
  · intro h;exact Fin.castAdd_inj.mp h
  · rintro rfl;rfl
private theorem same_bottom {m:ℕ}(i j:Fin m):i.natAdd m=j.natAdd m↔i=j:=by
  constructor
  · intro h;apply Fin.ext;have e:=congrArg Fin.val h;change m+i.val=m+j.val at e;omega
  · rintro rfl;rfl

theorem genuine_blocks {m:ℕ}(k:ℕ)(Y:Four)(z:Point m):
    let p:=plusScore Y z;let n:=minusScore Y z
    (jMatrix (2*(k:ℂ)) (pairScore Y (liftPoint z))).submatrix (sheetEquiv m) (sheetEquiv m)=
      fromBlocks (sameSheet (2*k) p n) (otherSheet n) (otherSheet n) (sameSheet (2*k) p n):=by
  intro p n
  let g:=pairScore Y (liftPoint z)
  have pp(i j:Fin m):g (i.castAdd m) (j.castAdd m)=p i j:=(score_four_sheets Y z i j).1
  have mm(i j:Fin m):g (i.natAdd m) (j.natAdd m)=p i j:=(score_four_sheets Y z i j).2.1
  have pm(i j:Fin m):g (i.castAdd m) (j.natAdd m)=n i j:=(score_four_sheets Y z i j).2.2.1
  have mp(i j:Fin m):g (i.natAdd m) (j.castAdd m)=n i j:=(score_four_sheets Y z i j).2.2.2
  have ra(i:Fin m):(∑t,g (i.castAdd m) t)=(∑t,(p i t+n i t)):=by rw [Fin.sum_univ_add,sum_add_distrib];simp only [pp,pm]
  have rb(i:Fin m):(∑t,g (i.natAdd m) t)=(∑t,(p i t+n i t)):=by rw [Fin.sum_univ_add,sum_add_distrib];simp only [mp,mm,add_comm]
  have ca(j:Fin m):(∑t,g t (j.castAdd m))=(∑t,(p t j+n t j)):=by rw [Fin.sum_univ_add,sum_add_distrib];simp only [pp,mp]
  have cb(j:Fin m):(∑t,g t (j.natAdd m))=(∑t,(p t j+n t j)):=by rw [Fin.sum_univ_add,sum_add_distrib];simp only [pm,mm,add_comm]
  have sLL(i:Fin m):sheetEquiv m (.inl (.inl i))=Sum.inl (i.castAdd m):=rfl
  have sLH(i:Fin m):sheetEquiv m (.inl (.inr i))=Sum.inr (i.castAdd m):=rfl
  have sRL(i:Fin m):sheetEquiv m (.inr (.inl i))=Sum.inl (i.natAdd m):=rfl
  have sRH(i:Fin m):sheetEquiv m (.inr (.inr i))=Sum.inr (i.natAdd m):=rfl
  have ds(i j:Fin m):i.natAdd m≠j.castAdd m:=Ne.symm (distinct_sheets _ _)
  change (jMatrix (2*(k:ℂ)) g).submatrix _ _=_
  ext u v
  rcases u with ((i|i)|(i|i)) <;>rcases v with ((j|j)|(j|j)) <;>
    simp only [Matrix.submatrix_apply,sLL,sLH,sRL,sRH,jMatrix,
      same_top,same_bottom,distinct_sheets,ds,ite_false,
      ra,rb,ca,cb,pp,pm,mp,mm,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,sameSheet,otherSheet]

def oddJac {m:ℕ}(k:ℕ)(Y:Four)(z:Point m):Matrix (Cartan m) (Cartan m) ℂ:=
  sameSheet (2*k) (plusScore Y z) (minusScore Y z)-otherSheet (minusScore Y z)

theorem even_jacobian {m:ℕ}(k:ℕ){Y:Four}{z:Point m}(R:regularFour (squareY Y) (squarePoint z)):
    sameSheet (2*k) (plusScore Y z) (minusScore Y z)+otherSheet (minusScore Y z)=
      (2:ℂ) • jMatrix (k:ℂ) (pairScore (squareY Y) (squarePoint z)):=by
  have e:=reduced_pair_score R
  ext u v;cases u <;>cases v <;>
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sameSheet,otherSheet,jMatrix,
      zero_add,add_zero,←neg_add,e,←Finset.mul_sum] <;>(try split_ifs) <;>ring

theorem genuine_log_jacobian_factor {m:ℕ}(k:ℕ){Y:Four}{z:Point m}(R:regularFour (squareY Y) (squarePoint z)):
    (jMatrix (2*(k:ℂ)) (pairScore Y (liftPoint z))).det=
    ((2:ℂ)^(2*m)*(jMatrix (k:ℂ) (pairScore (squareY Y) (squarePoint z))).det)*(oddJac k Y z).det:=by
  rw [←Matrix.det_submatrix_equiv_self (sheetEquiv m) (jMatrix (2*(k:ℂ)) (pairScore Y (liftPoint z))),
    genuine_blocks,parity_det,even_jacobian k R,Matrix.det_smul]
  simp only [Cartan,Fintype.card_sum,Fintype.card_fin,smul_eq_mul,show m+m=2*m by omega,oddJac]

#print axioms parity_det
#print axioms genuine_blocks
#print axioms genuine_log_jacobian_factor
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

