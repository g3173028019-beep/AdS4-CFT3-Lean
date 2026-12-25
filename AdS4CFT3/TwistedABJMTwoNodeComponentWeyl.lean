import AdS4CFT3.TwistedABJMFiniteChiralComponentMinimumRank
import AdS4CFT3.TwistedABJMTwoNodeChiralOrientationRigid
/-! # Component with two vertices on one node: Weyl degeneracy on the other

All chiral-active labels on the other node must join a
numerator and denominator to distinct labels on the two-node
side. There are exactly two possible orientations. On the
generic principal chamber the mixed-product rigidity proves
each orientation supports only one holonomy. Thus any third
label on that side forces an actual repeated limiting root.
This applies to a component inside a general finite-rank
boundary, with no assumption about the exterior components. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem two_classes_card_le_two {S:Finset J}(p q:J→Prop)
    (H:∀i∈S,p i∨q i)
    (P:∀i∈S,∀j∈S,p i→p j→i=j)
    (Q:∀i∈S,∀j∈S,q i→q j→i=j):S.card≤2:=by
  by_contra! E
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.mp E
  rcases H a ha with A|A <;> rcases H b hb with B|B <;> rcases H c hc with C|C
  all_goals first
    | exact ab (P a ha b hb A B)
    | exact ac (P a ha c hc A C)
    | exact bc (P b hb c hc B C)
    | exact ab (Q a ha b hb A B)
    | exact ac (Q a ha c hc A C)
    | exact bc (Q b hb c hc B C)

theorem component_mem_lower_iff {Y:Flavors}{ξ η:J→ℂ}(nx:∀i,ξ i≠0)
    {c:Component Y ξ η}{i:J}:
    i∈lowerComponent Y ξ η c ↔ component Y ξ η (.inl i)=c:=by
  simp [lowerComponent,activeLower,nx]
theorem component_mem_upper_iff {Y:Flavors}{ξ η:J→ℂ}(nz:∀i,η i≠0)
    {c:Component Y ξ η}{j:J}:
    j∈upperComponent Y ξ η c ↔ component Y ξ η (.inr j)=c:=by
  simp [upperComponent,activeUpper,nz]

theorem two_lower_component_upper_orientations
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c:Component (phaseFugacity θ) ξ η}{x y:J}
    (E:lowerComponent (phaseFugacity θ) ξ η c={x,y}){j:J}
    (hj:j∈upperComponent (phaseFugacity θ) ξ η c)
    (a:activeChiralVertex (phaseFugacity θ) ξ η (.inr j)):
    (edgeNum (phaseFugacity θ) (ξ x) (η j)=0∧edgeDen (phaseFugacity θ) (ξ y) (η j)=0)∨
      (edgeNum (phaseFugacity θ) (ξ y) (η j)=0∧edgeDen (phaseFugacity θ) (ξ x) (η j)=0):=by
  let Y:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨i,N⟩,⟨h,D⟩⟩:=active_upper_row_zero_and_pole Rows ny nt nx nz a
  have C:component Y ξ η (.inr j)=c:=(component_mem_upper_iff nz).mp hj
  have I:i∈lowerComponent Y ξ η c:=(component_mem_lower_iff nx).mpr
    ((actual_singular_edge_same_component ny (fun H=>H.1 N)).trans C)
  have K:h∈lowerComponent Y ξ η c:=(component_mem_lower_iff nx).mpr
    ((actual_singular_edge_same_component ny (fun H=>H.2 D)).trans C)
  rw [E] at I K
  simp only [mem_insert,mem_singleton] at I K
  have ne:i≠h:=fun G=>principal_zero_pole_separation P (nx i) ⟨N,G.symm▸D⟩
  rcases I with rfl|rfl <;> rcases K with rfl|rfl
  · exact False.elim (ne rfl)
  · exact Or.inl ⟨N,D⟩
  · exact Or.inr ⟨N,D⟩
  · exact False.elim (ne rfl)

theorem two_upper_component_lower_orientations
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c:Component (phaseFugacity θ) ξ η}{u v:J}
    (E:upperComponent (phaseFugacity θ) ξ η c={u,v}){i:J}
    (hi:i∈lowerComponent (phaseFugacity θ) ξ η c)
    (a:activeChiralVertex (phaseFugacity θ) ξ η (.inl i)):
    (edgeNum (phaseFugacity θ) (ξ i) (η u)=0∧edgeDen (phaseFugacity θ) (ξ i) (η v)=0)∨
      (edgeNum (phaseFugacity θ) (ξ i) (η v)=0∧edgeDen (phaseFugacity θ) (ξ i) (η u)=0):=by
  let Y:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨j,N⟩,⟨h,D⟩⟩:=active_lower_row_zero_and_pole Rows ny nt nx nz a
  have C:component Y ξ η (.inl i)=c:=(component_mem_lower_iff nx).mp hi
  have I:j∈upperComponent Y ξ η c:=(component_mem_upper_iff nz).mpr
    ((actual_singular_edge_same_component ny (fun H=>H.1 N)).symm.trans C)
  have K:h∈upperComponent Y ξ η c:=(component_mem_upper_iff nz).mpr
    ((actual_singular_edge_same_component ny (fun H=>H.2 D)).symm.trans C)
  rw [E] at I K
  simp only [mem_insert,mem_singleton] at I K
  have ne:j≠h:=fun G=>principal_zero_pole_separation P (nx i) ⟨N,G.symm▸D⟩
  rcases I with rfl|rfl <;> rcases K with rfl|rfl
  · exact False.elim (ne rfl)
  · exact Or.inl ⟨N,D⟩
  · exact Or.inr ⟨N,D⟩
  · exact False.elim (ne rfl)

theorem generic_two_lower_component_upper_card_le_two_of_inj
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c:Component (phaseFugacity θ) ξ η}(L:(lowerComponent (phaseFugacity θ) ξ η c).card=2)
    (H:∀j∈upperComponent (phaseFugacity θ) ξ η c,activeChiralVertex (phaseFugacity θ) ξ η (.inr j))
    (inj:Function.Injective η):
    (upperComponent (phaseFugacity θ) ξ η c).card≤2:=by
  let Y:=phaseFugacity θ
  obtain ⟨x,y,_,E⟩:=card_eq_two.mp L
  let p:=fun j=>edgeNum Y (ξ x) (η j)=0∧edgeDen Y (ξ y) (η j)=0
  let q:=fun j=>edgeNum Y (ξ y) (η j)=0∧edgeDen Y (ξ x) (η j)=0
  have M:=generic_principal_mixed_products_distinct P A
  apply two_classes_card_le_two p q
  · intro j hj;exact two_lower_component_upper_orientations P nt Rows nx nz E hj (H j hj)
  · intro i hi j hj I J;exact inj (fixed_lower_pair_oriented_upper_unique M (nx y) I.1 I.2 J.1 J.2)
  · intro i hi j hj I J;exact inj (fixed_lower_pair_oriented_upper_unique M (nx x) I.1 I.2 J.1 J.2)

theorem generic_two_upper_component_lower_card_le_two_of_inj
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {c:Component (phaseFugacity θ) ξ η}(U:(upperComponent (phaseFugacity θ) ξ η c).card=2)
    (H:∀i∈lowerComponent (phaseFugacity θ) ξ η c,activeChiralVertex (phaseFugacity θ) ξ η (.inl i))
    (inj:Function.Injective ξ):
    (lowerComponent (phaseFugacity θ) ξ η c).card≤2:=by
  let Y:=phaseFugacity θ
  obtain ⟨u,v,_,E⟩:=card_eq_two.mp U
  let p:=fun i=>edgeNum Y (ξ i) (η u)=0∧edgeDen Y (ξ i) (η v)=0
  let q:=fun i=>edgeNum Y (ξ i) (η v)=0∧edgeDen Y (ξ i) (η u)=0
  have M:=generic_principal_mixed_products_distinct P A
  apply two_classes_card_le_two p q
  · intro i hi;exact two_upper_component_lower_orientations P nt Rows nx nz E hi (H i hi)
  · intro i hi j hj I J;exact inj (fixed_upper_pair_oriented_lower_unique M (phaseFugacity_nonzero θ) (nz u) I.1 I.2 J.1 J.2)
  · intro i hi j hj I J;exact inj (fixed_upper_pair_oriented_lower_unique M (phaseFugacity_nonzero θ) (nz v) I.1 I.2 J.1 J.2)

#print axioms generic_two_lower_component_upper_card_le_two_of_inj
#print axioms generic_two_upper_component_lower_card_le_two_of_inj
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
