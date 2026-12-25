import Mathlib.Tactic
/-! # Classification of the actual four-site quadratic Wick graphs
Two slots at each of four null-polarized sites and no self-contractions.
The graph is a loopless multigraph of valence two. Opposite edge
multiplicities are equal and the three independent multiplicities sum
to two. Hence the only connected shapes are the three simple cycles;
the only disconnected shapes are three disjoint double-edge pairings.
This is a statement about arbitrary original labeled Wick involutions,
not an enumeration defined by those candidate shapes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FourSiteStress
open Finset
abbrev Slot:=Prod (Fin 4) Bool
abbrev Sewing:={m:Equiv.Perm Slot//(∀p,m (m p)=p)∧∀p,(m p).1≠p.1}

def edge (m:Sewing)(i j:Fin 4):ℕ:=
  ∑v:Slot,if v.1=i∧(m.val v).1=j then 1 else 0

theorem reversal (m:Sewing)(i j:Fin 4):edge m i j=edge m j i:=by
  have e:=Equiv.sum_comp m.val (fun v:Slot=>if v.1=j∧(m.val v).1=i then (1:ℕ) else 0)
  rw [edge,edge,←e];apply sum_congr rfl;intro v _;simp only [m.property.1]
  by_cases a:v.1=i <;>by_cases b:(m.val v).1=j <;>simp [a,b]

theorem no_loop (m:Sewing)(i:Fin 4):edge m i i=0:=by
  apply sum_eq_zero;intro v _
  by_cases f:v.1=i
  · simp [f,show (m.val v).1≠i from f ▸ m.property.2 v]
  · simp [f]

theorem row_count (m:Sewing)(i:Fin 4):
    ∑j:Fin 4,edge m i j=2:=by
  unfold edge;rw [sum_comm,Fintype.sum_prod_type,sum_eq_single i]
  · simp [ite_and]
  · intro j _ ne;simp [ne]
  · simp

theorem count_slots (m:Sewing)(i j:Fin 4):edge m i j=
    (if (m.val (i,false)).1=j then 1 else 0)+(if (m.val (i,true)).1=j then 1 else 0):=by
  unfold edge;rw [Fintype.sum_prod_type,sum_eq_single i]
  · rw [Fintype.sum_bool];simp [add_comm]
  · intro k _ ne;simp [ne]
  · simp

theorem opposite_edges (m:Sewing):
    edge m 0 1=edge m 2 3 ∧ edge m 0 2=edge m 1 3 ∧ edge m 0 3=edge m 1 2 ∧
    edge m 0 1+edge m 0 2+edge m 0 3=2:=by
  have a:=row_count m 0;have b:=row_count m 1;have c:=row_count m 2;have d:=row_count m 3
  simp only [Fin.sum_univ_four,no_loop,add_zero,zero_add] at a b c d
  have ba:=reversal m 1 0;have ca:=reversal m 2 0;have cb:=reversal m 2 1
  have da:=reversal m 3 0;have db:=reversal m 3 1;have dc:=reversal m 3 2
  omega

inductive Shape where
  | doubled01 | doubled02 | doubled03 | missing01 | missing02 | missing03
deriving Fintype,DecidableEq

def multiplicities:Shape→ℕ×ℕ×ℕ
  | .doubled01=>(2,0,0)
  | .doubled02=>(0,2,0)
  | .doubled03=>(0,0,2)
  | .missing01=>(0,1,1)
  | .missing02=>(1,0,1)
  | .missing03=>(1,1,0)

def signature (m:Sewing):ℕ×ℕ×ℕ:=(edge m 0 1,edge m 0 2,edge m 0 3)

theorem all_six_only (m:Sewing):∃!s:Shape,signature m=multiplicities s:=by
  have ⟨_,_,_,sum⟩:=opposite_edges m
  have shape:∃s:Shape,signature m=multiplicities s:=by
    by_cases a:edge m 0 1=2
    · exact ⟨.doubled01,Prod.ext a (Prod.ext (by dsimp [signature,multiplicities];omega) (by dsimp [signature,multiplicities];omega))⟩
    by_cases b:edge m 0 2=2
    · exact ⟨.doubled02,Prod.ext (by dsimp [signature,multiplicities];omega) (Prod.ext b (by dsimp [signature,multiplicities];omega))⟩
    by_cases c:edge m 0 3=2
    · exact ⟨.doubled03,Prod.ext (by dsimp [signature,multiplicities];omega) (Prod.ext (by dsimp [signature,multiplicities];omega) c)⟩
    by_cases za:edge m 0 1=0
    · exact ⟨.missing01,Prod.ext za (Prod.ext (by dsimp [signature,multiplicities];omega) (by dsimp [signature,multiplicities];omega))⟩
    by_cases zb:edge m 0 2=0
    · exact ⟨.missing02,Prod.ext (by dsimp [signature,multiplicities];omega) (Prod.ext zb (by dsimp [signature,multiplicities];omega))⟩
    exact ⟨.missing03,Prod.ext (by dsimp [signature,multiplicities];omega) (Prod.ext (by dsimp [signature,multiplicities];omega) (by dsimp [signature,multiplicities];omega))⟩
  obtain ⟨s,hs⟩:=shape;refine ⟨s,hs,?_⟩;intro t ht
  have e:=ht.symm.trans hs;cases s <;>cases t <;>first|rfl|contradiction

theorem single_link (m:Sewing)(i j:Fin 4)(h:edge m i j=1):∃!b:Bool,(m.val (i,b)).1=j:=by
  rw [count_slots] at h
  by_cases f:(m.val (i,false)).1=j
  · refine ⟨false,f,?_⟩;intro b h';cases b;rfl;simp [f,h'] at h
  · have t:(m.val (i,true)).1=j:=by by_contra z;simp [f,z] at h
    refine ⟨true,t,?_⟩;intro b h';cases b;exact (f h').elim;rfl

theorem double_link (m:Sewing)(i j:Fin 4)(h:edge m i j=2):∀b:Bool,(m.val (i,b)).1=j:=by
  rw [count_slots] at h
  intro b;cases b
  · by_contra f;simp [f] at h;split at h <;>omega
  · by_contra t;simp [t] at h;split at h <;>omega

#print axioms opposite_edges
#print axioms all_six_only
end AdS4CFT3.M2FourSiteStress
