import AdS4CFT3.DibaryonOpenWords
/-! Closed form for a two-species alternating open word under the
chiral F-term relation. It uses only commutation of the two composite
endomorphisms, never of the three elementary field matrices. -/
noncomputable section
namespace AdS4CFT3.DibaryonWordOrdering
open DibaryonOpenWords
open ABJM (ColorMatrix)
open scoped BigOperators
def count {j:ℕ} (f:Fin j→Bool) (b:Bool):ℕ:=∑i,if f i=b then 1 else 0
theorem counts {j:ℕ} (f:Fin (j+1)→Bool) (b:Bool):
    count f b=(if f 0=b then 1 else 0)+count (fun i:Fin j=>f i.succ) b:=by unfold count;rw [Fin.sum_univ_succ]
theorem comp {j:ℕ} (f:Fin j→Bool) (π:Equiv.Perm (Fin j)) (b:Bool):count (f∘π) b=count f b:=
  Equiv.sum_comp π (fun i:Fin j=>if f i=b then 1 else 0)
def select {N:ℕ} (B D:ColorMatrix N) (b:Bool):ColorMatrix N:=if b then star B else star D
theorem chain_eq {N:ℕ} (C B D:ColorMatrix N) (h:Commute (C*B) (C*D)) (j:ℕ) (f:Fin j→Bool):
    chain j (fun _=>C) (fun i=>select B D (f i))=(C*B)^(count f true)*(C*D)^(count f false)*C:=by
  induction j with
  | zero=>simp [chain,count]
  | succ j ih=>
    rw [chain,ih fun i=>f i.succ,counts f true,counts f false]
    cases e:f 0
    · simp only [e,select,Bool.false_eq_true,↓reduceIte,star_star,zero_add,Nat.one_add]
      rw [pow_succ' (C*D)]
      let m:=count (fun i:Fin j=>f i.succ) true;let n:=count (fun i:Fin j=>f i.succ) false
      calc (C*D)*((C*B)^m*(C*D)^n*C)=((C*D)*(C*B)^m)*((C*D)^n*C):=by simp [Matrix.mul_assoc]
           _=_:=by rw [(h.pow_left m).symm.eq];simp [Matrix.mul_assoc,m,n]
    · simp only [e,select,Bool.true_eq_false,↓reduceIte,star_star,Nat.one_add,zero_add]
      rw [pow_succ' (C*B)];simp [Matrix.mul_assoc]
theorem sym_eq {N:ℕ} (C B D:ColorMatrix N) (h:Commute (C*B) (C*D)) (j:ℕ) (f:Fin j→Bool):
    symm j (fun _=>C) (fun i=>select B D (f i))=(C*B)^(count f true)*(C*D)^(count f false)*C:=by
  have H (σ:Equiv.Perm (Fin (j+1))) (π:Equiv.Perm (Fin j)):
      chain j ((fun _:Fin (j+1)=>C)∘σ) ((fun i=>select B D (f i))∘π)=
      (C*B)^(count f true)*(C*D)^(count f false)*C:=by
    have x:=chain_eq C B D h j (f∘π);rw [comp,comp] at x;exact x
  unfold DibaryonOpenWords.symm
  simp only [H,avg_const]
end AdS4CFT3.DibaryonWordOrdering
#print axioms AdS4CFT3.DibaryonWordOrdering.sym_eq
