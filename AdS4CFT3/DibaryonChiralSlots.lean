import AdS4CFT3.DibaryonChiralProfiles
import AdS4CFT3.DibaryonWordOrdering
/-! Identification of the symmetric gauge-covariant lift of a chiral
normal profile with a fixed ordered matrix word. Equality uses the
F-term commutator of AB composites, not commutativity of color fields. -/
noncomputable section
namespace AdS4CFT3.DibaryonChiralSlots
open DibaryonChiralProfiles DibaryonWordLift DibaryonOpenWords DibaryonWordOrdering ProjectiveBiform MvPolynomial
open ABJM (ColorMatrix)
open scoped BigOperators
theorem l (a b:ℕ) (i:Flavor):left (expn a b) i=if i=0 then a+b+1 else 0:=by
  change expn a b (.inl i)=_;by_cases z:i=0 <;> simp [expn,Finsupp.single_apply,eq_comm,z]
theorem r (a b:ℕ) (i:Flavor):right (expn a b) i=(if i=1 then a else 0)+(if i=2 then b else 0):=by
  change expn a b (.inr i)=_;simp [expn,Finsupp.single_apply,eq_comm]
theorem inhabited_fiber {m:ℕ} (o:Flavor→₀ℕ) (h:o.degree=m) (i:Fin m):0<o (slots o h i).1:=
  (Nat.zero_le _).trans_lt (slots o h i).2.isLt
theorem slot_count {m:ℕ} (o:Flavor→₀ℕ) (h:o.degree=m) (a:Flavor):
    (∑i:Fin m,if (slots o h i).1=a then 1 else 0)=o a:=by
  rw [(slots o h).sum_comp (fun i=>if i.1=a then 1 else 0),Fintype.sum_sigma]
  have M (i:Flavor):(∑_:Fin (o i),if i=a then 1 else 0)=(if i=a then o a else 0):=by by_cases z:i=a <;> simp [z]
  simp only [M,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem complementary {j:ℕ} (f:Fin j→Bool):count f true+count f false=j:=by
  simp only [count,←Finset.sum_add_distrib]
  have h (i:Fin j):(if f i=true then 1 else 0)+(if f i=false then 1 else 0)=1:=by cases f i <;> decide
  simp [h]
def fields {N:ℕ} (C B D:ColorMatrix N):Y N:=![C,star B,star D]
theorem word {N:ℕ} (C B D:ColorMatrix N) (flat:Commute (C*B) (C*D)) (a b:ℕ):
    liftWord (a+b) (fields C B D) (profile a b)=(C*B)^a*(C*D)^b*C:=by
  let e:=expn a b
  have G:=DibaryonChiralProfiles.grade a b
  let Gh:=DibaryonWordLift.grade (a+b) e G
  let L:=fun i:Fin (a+b+1)=>(slots (left e) Gh.1 i).1
  let R:=fun i:Fin (a+b)=>(slots (right e) Gh.2 i).1
  let f:=fun i:Fin (a+b)=>decide (R i=1)
  have L0 (i):L i=0:=by
    have h:0<left e (L i):=inhabited_fiber _ _ i
    rw [show left e (L i)=_ from l a b (L i)] at h;split at h <;> omega
  have R0 (i):R i≠0:=by
    intro x;have h:0<right e (R i):=inhabited_fiber _ _ i
    rw [x,show right e 0=_ from r a b 0] at h;norm_num at h
  have T:count f true=a:=by
    simp only [count,f,decide_eq_true_eq]
    rw [show (∑i,if R i=1 then 1 else 0)=right e 1 from slot_count _ _ _]
    simp [e,r]
  have F:count f false=b:=by have h:=complementary f;omega
  have E1:(fun i:Fin (a+b+1)=>fields C B D (L i))=fun _=>C:=by funext i;rw [L0];rfl
  have E2:(fun i:Fin (a+b)=>fields C B D (R i))=fun i=>select B D (f i):=by
    funext i;have n:=R0 i
    change fields C B D (R i)=select B D (decide (R i=1))
    generalize h:R i=t at n ⊢
    fin_cases t <;> simp_all [fields,select]
  rw [DibaryonChiralProfiles.mono,DibaryonWordLift.mono,one_smul,mon,dif_pos G]
  change symm (a+b) (fun i=>fields C B D (L i)) (fun i=>fields C B D (R i))=_
  rw [E1,E2,sym_eq C B D flat,T,F]
end AdS4CFT3.DibaryonChiralSlots
#print axioms AdS4CFT3.DibaryonChiralSlots.word
