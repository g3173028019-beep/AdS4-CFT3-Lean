import AdS4CFT3.M2AllRankOrderedStressTriangle
/-! # Why an ordered three-site quadratic correlator has exactly eight sewings
There are no nonzero self-contractions for a repeated null polarization.
Putting the two remaining slots at each site around an oriented triangle
is not an assumption: the degree equations force exactly one edge to
each distinct site. The clockwise choice at the three sites is the
only labeling information needed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankOrdered
open Finset
abbrev TriangleSlot:=Prod (Fin 3) Bool
abbrev GenuineTriangle:={m:Equiv.Perm TriangleSlot//(∀p,m (m p)=p)∧∀p,(m p).1≠p.1}

def nextSite:Fin 3≃Fin 3 where
  toFun:=![1,2,0]
  invFun:=![2,0,1]
  left_inv i:=by fin_cases i <;>rfl
  right_inv i:=by fin_cases i <;>rfl

theorem next_distinct (i:Fin 3):nextSite i≠i:=by fin_cases i <;>decide
theorem prev_distinct (i:Fin 3):nextSite.symm i≠i:=by fin_cases i <;>decide
theorem last_distinct (i:Fin 3):nextSite (nextSite i)≠i:=by fin_cases i <;>decide
theorem other_site {i j:Fin 3}(a:j≠i)(b:j≠nextSite i):j=nextSite.symm i:=by
  fin_cases i <;>fin_cases j <;>first|rfl|exact (a rfl).elim|exact (b rfl).elim

def links (m:GenuineTriangle)(i j:Fin 3):ℕ:=
  ∑p:TriangleSlot,if p.1=i∧(m.val p).1=j then 1 else 0

theorem links_reverse (m:GenuineTriangle)(i j:Fin 3):links m i j=links m j i:=by
  have e:=Equiv.sum_comp m.val (fun p:TriangleSlot=>if p.1=j∧(m.val p).1=i then (1:ℕ) else 0)
  rw [links,links,←e];apply sum_congr rfl;intro p _;simp only [m.property.1]
  by_cases a:p.1=i <;>by_cases b:(m.val p).1=j <;>simp [a,b]

theorem site_degree (m:GenuineTriangle)(i:Fin 3):∑j:Fin 3,links m i j=2:=by
  unfold links;rw [sum_comm,Fintype.sum_prod_type,sum_eq_single i]
  · simp [ite_and]
  · intro j _ ne;simp [ne]
  · simp

theorem diagonal_links (m:GenuineTriangle)(i:Fin 3):links m i i=0:=by
  apply sum_eq_zero;intro p _
  by_cases e:p.1=i
  · simp [e,show (m.val p).1≠i from e ▸ m.property.2 p]
  · simp [e]

theorem two_bits_count (m:GenuineTriangle)(i j:Fin 3):links m i j=
    (if (m.val (i,false)).1=j then 1 else 0)+(if (m.val (i,true)).1=j then 1 else 0):=by
  unfold links;rw [Fintype.sum_prod_type,sum_eq_single i]
  · rw [Fintype.sum_bool];simp [add_comm]
  · intro k _ ne;simp [ne]
  · simp

theorem distinct_sites_one (m:GenuineTriangle)(i j:Fin 3)(ne:i≠j):links m i j=1:=by
  have a:=site_degree m 0;have b:=site_degree m 1;have c:=site_degree m 2
  simp only [Fin.sum_univ_three,diagonal_links,zero_add,add_zero] at a b c
  have ba:=links_reverse m 1 0;have ca:=links_reverse m 2 0;have cb:=links_reverse m 2 1
  have p01:links m 0 1=1:=by omega
  have p02:links m 0 2=1:=by omega
  have p12:links m 1 2=1:=by omega
  have p10:=ba.trans p01;have p20:=ca.trans p02;have p21:=cb.trans p12
  fin_cases i <;>fin_cases j <;>first|exact (ne rfl).elim|exact p01|exact p02|exact p12|exact p10|exact p20|exact p21

theorem unique_clockwise (m:GenuineTriangle)(i:Fin 3):∃!bit:Bool,(m.val (i,bit)).1=nextSite i:=by
  have count:=distinct_sites_one m i (nextSite i) (Ne.symm (next_distinct i))
  rw [two_bits_count] at count
  by_cases f:(m.val (i,false)).1=nextSite i
  · refine ⟨false,f,?_⟩;intro bit h;cases bit; rfl;simp [f,h] at count
  · have t:(m.val (i,true)).1=nextSite i:=by by_contra z;simp [f,z] at count
    refine ⟨true,t,?_⟩;intro bit h;cases bit;exact (f h).elim;rfl

def outgoing (m:GenuineTriangle):TriangleChoice:=fun i=>(unique_clockwise m i).choose

theorem clockwise_iff (m:GenuineTriangle)(i:Fin 3)(bit:Bool):
    (m.val (i,bit)).1=nextSite i ↔ bit=outgoing m i:=by
  obtain ⟨h,unique⟩:=(unique_clockwise m i).choose_spec
  exact ⟨unique bit,fun eq=>eq ▸ h⟩

def pairingRule (w:TriangleChoice)(p:TriangleSlot):TriangleSlot:=
  if p.2=w p.1 then (nextSite p.1,!(w (nextSite p.1))) else (nextSite.symm p.1,w (nextSite.symm p.1))

theorem circle_involution (w:TriangleChoice)(p:TriangleSlot):pairingRule w (pairingRule w p)=p:=by
  rcases p with ⟨i,v⟩;by_cases e:v=w i
  · simp [pairingRule,e]
  · simp [pairingRule,e];cases a:w i <;>cases v <;>simp_all

def toGenuine (w:TriangleChoice):GenuineTriangle:=
  ⟨⟨pairingRule w,pairingRule w,circle_involution w,circle_involution w⟩,circle_involution w,
    fun p=>by change (pairingRule w p).1≠p.1;unfold pairingRule;split <;>first|exact next_distinct _|exact prev_distinct _⟩

theorem full_involution_reconstructed (m:GenuineTriangle)(p:TriangleSlot):
    m.val p=pairingRule (outgoing m) p:=by
  rcases p with ⟨i,b⟩
  let q:=m.val (i,b)
  have rev:m.val (q.1,q.2)=(i,b):=m.property.1 _
  have backSite:(m.val (q.1,q.2)).1=i:=congrArg Prod.fst rev
  by_cases e:b=outgoing m i
  · have f:q.1=nextSite i:=(clockwise_iff m i b).mpr e
    have notClock:q.2≠outgoing m q.1:=by
      intro bad;have z:=(clockwise_iff m q.1 q.2).mpr bad
      rw [backSite,f] at z;exact last_distinct i z.symm
    have bit:q.2= !(outgoing m q.1):=by cases a:q.2 <;>cases d:outgoing m q.1 <;>simp_all
    change q=pairingRule _ (i,b);rw [pairingRule,if_pos e]
    exact Prod.ext f (f ▸ bit)
  · have notNext:q.1≠nextSite i:=fun eq=>e ((clockwise_iff m i b).mp eq)
    have f:q.1=nextSite.symm i:=other_site (m.property.2 (i,b)) notNext
    have eq:(m.val (q.1,q.2)).1=nextSite q.1:=by rw [backSite,f,Equiv.apply_symm_apply]
    have bit:=(clockwise_iff m q.1 q.2).mp eq
    change q=pairingRule _ (i,b);rw [pairingRule,if_neg e]
    exact Prod.ext f (f ▸ bit)

theorem eight_distinct_sewings:Function.Bijective toGenuine:=by
  constructor
  · intro w v eq;funext i
    have get:=congrArg (fun m:GenuineTriangle=>(m.val (i,w i)).1) eq
    change (pairingRule w (i,w i)).1=(pairingRule v (i,w i)).1 at get
    by_contra bad;simp [pairingRule,bad] at get
    have :=congrArg nextSite get;simp only [Equiv.apply_symm_apply] at this;exact last_distinct i this
  · intro m;refine ⟨outgoing m,Subtype.ext ?_⟩
    apply Equiv.ext;intro p;exact (full_involution_reconstructed m p).symm

theorem exact_sewing_count:Fintype.card GenuineTriangle=8:=by
  rw [←Fintype.card_congr (Equiv.ofBijective toGenuine eight_distinct_sewings)]
  norm_num [TriangleChoice]

#print axioms eight_distinct_sewings
#print axioms exact_sewing_count
end AdS4CFT3.M2AllRankOrdered
