import AdS4CFT3.M2CherednikGeneratedPBW
/-! # The actual momentum filtration at finite N
Order bounds refer to nonzero PBW coefficients of the genuine operator.
Left multiplication by a polynomial or Weyl element preserves order;
a Dunkl momentum raises it by at most one, its two contact terms never
raising it. The full filtered algebra law is independent of the period. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D)
variable {N:ℕ}

def degreeSpace (N d:ℕ):Submodule ℂ (Coefficients N) where
  carrier:={A | ∀u:Label N,d<height u.2 → A u=0}
  add_mem' :=by intro A B hA hB u hu;change A u+B u=0;rw [hA u hu,hB u hu,add_zero]
  zero_mem' :=by intro u _;rfl
  smul_mem' :=by intro z A hA u hu;change z • A u=0;rw [hA u hu,smul_zero]

def ofOrder (N:ℕ)(c:ℂ)(d:ℕ):Submodule ℂ (Op N):=(degreeSpace N d).map (normalAction N c)

theorem within_order (d:ℕ)(A:Coefficients N):
    A∈degreeSpace N d ↔ ∀u∈A.support,height u.2≤d:=by
  constructor
  · intro h u inside
    by_contra! big;exact Finsupp.mem_support_iff.mp inside (h u big)
  · intro h u big
    by_contra ne;exact (not_lt_of_ge (h u (Finsupp.mem_support_iff.mpr ne))) big

theorem read_order (c:ℂ)(d:ℕ)(A:Coefficients N):
    normalAction N c A∈ofOrder N c d ↔ ∀u∈A.support,height u.2≤d:=by
  rw [←within_order];constructor
  · rintro ⟨B,hB,eq⟩;rwa [←faithful_normal_order c eq]
  · intro h;exact ⟨A,h,rfl⟩

theorem order_increases (c:ℂ){a b:ℕ}(small:a≤b):ofOrder N c a≤ofOrder N c b:=by
  rintro T ⟨A,hA,rfl⟩
  exact ⟨A,(within_order b A).mpr (fun u h=>((within_order a A).mp hA u h).trans small),rfl⟩

theorem entry_bound (c:ℂ)(u:Label N)(f:State N){d:ℕ}(small:height u.2≤d):
    normalTerm c u f∈ofOrder N c d:=by
  rw [←one_label,read_order];intro v hv
  have vu:v=u:=by
    by_contra ne
    exact Finsupp.mem_support_iff.mp hv (Finsupp.single_eq_of_ne ne)
  rwa [vu]

theorem ordered_left_operator (c:ℂ)(a b:ℕ)(T:Op N)
    (h:∀u:Label N,∀f:State N,height u.2≤a→T*normalTerm c u f∈ofOrder N c b)
    {Z:Op N}(hZ:Z∈ofOrder N c a):T*Z∈ofOrder N c b:=by
  obtain ⟨A,hA,rfl⟩:=hZ
  rw [action_as_sum,Finset.mul_sum]
  exact (ofOrder N c b).sum_mem (fun u hu=>h u _ ((within_order _ _).mp hA _ hu))

theorem mul_position_bound (c:ℂ)(f:State N)(d:ℕ){T:Op N}(h:T∈ofOrder N c d):
    posOp f*T∈ofOrder N c d:=by
  apply ordered_left_operator c d d _ _ h
  intro u z small;rw [left_position_entry];exact entry_bound _ _ _ small

theorem mul_permutation_bound (c:ℂ)(g:Group N)(d:ℕ){T:Op N}(h:T∈ofOrder N c d):
    permOp g*T∈ofOrder N c d:=by
  apply ordered_left_operator c d d _ _ h
  intro u z small;rw [left_permutation_entry]
  apply entry_bound;exact (transport_degree g u.2).le.trans small

theorem mul_momentum_bound (c:ℂ)(i:Fin N)(d:ℕ){T:Op N}(h:T∈ofOrder N c d):
    D c i*T∈ofOrder N c (d+1):=by
  apply ordered_left_operator c d (d+1) _ _ h
  intro u z small;rw [left_momentum_entry];apply (ofOrder N c _).sub_mem
  · apply (ofOrder N c _).add_mem
    · apply entry_bound;simpa only [prepend_degree] using Nat.add_le_add_right small 1
    · exact entry_bound c u _ (by omega)
  · apply (ofOrder N c _).smul_mem;apply (ofOrder N c _).sum_mem
    intro j _;apply entry_bound
    exact (transport_degree _ _).le.trans (by omega)

theorem mul_word_bound (c:ℂ)(l:List (Fin N))(d:ℕ){T:Op N}(h:T∈ofOrder N c d):
    momenta c l*T∈ofOrder N c (l.length+d):=by
  induction l with
  | nil=>simpa only [momenta,one_mul,List.length_nil,zero_add] using h
  | cons i l ih=>
    rw [momenta,mul_assoc]
    simpa only [List.length_cons,Nat.add_right_comm l.length 1 d] using
      mul_momentum_bound c i (l.length+d) ih

theorem mul_entry_bound (c:ℂ)(u:Label N)(f:State N)(d:ℕ){T:Op N}(h:T∈ofOrder N c d):
    normalTerm c u f*T∈ofOrder N c (height u.2+d):=by
  change (posOp f*momenta c (colorList u.2)*permOp u.1)*T∈_
  simp only [mul_assoc]
  exact mul_position_bound c f _ (mul_word_bound c _ d (mul_permutation_bound c _ d h))

/-- This is the true submodule filtration on the concrete image, not just
a weight assigned to a syntactic word that could subsequently cancel. -/
theorem actual_filtered_product (c:ℂ)(a b:ℕ){T U:Op N}
    (t:T∈ofOrder N c a)(u:U∈ofOrder N c b):T*U∈ofOrder N c (a+b):=by
  obtain ⟨A,hA,rfl⟩:=t;rw [action_as_sum,Finset.sum_mul]
  apply (ofOrder N c _).sum_mem;intro v hv
  apply order_increases c (Nat.add_le_add_right ((within_order a A).mp hA v hv) b)
  exact mul_entry_bound c v _ b u

#print axioms read_order
#print axioms actual_filtered_product
end AdS4CFT3.M2CherednikPBW
