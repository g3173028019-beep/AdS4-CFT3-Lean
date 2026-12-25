import AdS4CFT3.TwistedABJMRankFiveAllActiveShape
/-! # Genuine repeated anchors in the larger sides of the rank-five components

The two-orientation argument is local to each actual divisor
component. With its three labels on the larger side and only
two labels on the opposite side, two of the three must have
the same physical coordinate. Choose the duplicated lower
root from the (3,2) component and the duplicated upper root
from the (2,3) component. Each of those actual repeated rows
has exactly one zero neighbor and one pole neighbor on the
other node, all other links (including the other component)
regular. This prepares the physical derivative phase argument. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem generic_two_upper_component_repeated_lower
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){c:Component (phaseFugacity θ) ξ η}
    (U:(upperComponent (phaseFugacity θ) ξ η c).card=2)
    (L:2<(lowerComponent (phaseFugacity θ) ξ η c).card)
    (H:∀i∈lowerComponent (phaseFugacity θ) ξ η c,activeChiralVertex (phaseFugacity θ) ξ η (.inl i)):
    ∃i∈lowerComponent (phaseFugacity θ) ξ η c,
      ∃j∈lowerComponent (phaseFugacity θ) ξ η c,i≠j∧ξ i=ξ j:=by
  by_contra! B
  let Y:=phaseFugacity θ
  obtain ⟨u,v,_,E⟩:=card_eq_two.mp U
  let p:=fun i=>edgeNum Y (ξ i) (η u)=0∧edgeDen Y (ξ i) (η v)=0
  let q:=fun i=>edgeNum Y (ξ i) (η v)=0∧edgeDen Y (ξ i) (η u)=0
  have M:=generic_principal_mixed_products_distinct P A
  have T:(lowerComponent (phaseFugacity θ) ξ η c).card≤2:=by
    apply two_classes_card_le_two p q
    · intro i hi;exact two_upper_component_lower_orientations P nt Rows nx nz E hi (H i hi)
    · intro i hi j hj I J
      by_contra ne
      exact B i hi j hj ne (fixed_upper_pair_oriented_lower_unique M (phaseFugacity_nonzero θ) (nz u) I.1 I.2 J.1 J.2)
    · intro i hi j hj I J
      by_contra ne
      exact B i hi j hj ne (fixed_upper_pair_oriented_lower_unique M (phaseFugacity_nonzero θ) (nz v) I.1 I.2 J.1 J.2)
  omega

theorem generic_two_lower_component_repeated_upper
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){c:Component (phaseFugacity θ) ξ η}
    (L:(lowerComponent (phaseFugacity θ) ξ η c).card=2)
    (U:2<(upperComponent (phaseFugacity θ) ξ η c).card)
    (H:∀j∈upperComponent (phaseFugacity θ) ξ η c,activeChiralVertex (phaseFugacity θ) ξ η (.inr j)):
    ∃i∈upperComponent (phaseFugacity θ) ξ η c,
      ∃j∈upperComponent (phaseFugacity θ) ξ η c,i≠j∧η i=η j:=by
  by_contra! B
  let Y:=phaseFugacity θ
  obtain ⟨x,y,_,E⟩:=card_eq_two.mp L
  let p:=fun j=>edgeNum Y (ξ x) (η j)=0∧edgeDen Y (ξ y) (η j)=0
  let q:=fun j=>edgeNum Y (ξ y) (η j)=0∧edgeDen Y (ξ x) (η j)=0
  have M:=generic_principal_mixed_products_distinct P A
  have T:(upperComponent (phaseFugacity θ) ξ η c).card≤2:=by
    apply two_classes_card_le_two p q
    · intro j hj;exact two_lower_component_upper_orientations P nt Rows nx nz E hj (H j hj)
    · intro i hi j hj I J
      by_contra ne
      exact B i hi j hj ne (fixed_lower_pair_oriented_upper_unique M (nx y) I.1 I.2 J.1 J.2)
    · intro i hi j hj I J
      by_contra ne
      exact B i hi j hj ne (fixed_lower_pair_oriented_upper_unique M (nx x) I.1 I.2 J.1 J.2)
  omega

theorem active_lower_row_two_upper_component_simple
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){c:Component (phaseFugacity θ) ξ η}
    (U:(upperComponent (phaseFugacity θ) ξ η c).card=2)
    {i:J}(hi:i∈lowerComponent (phaseFugacity θ) ξ η c)
    (a:activeChiralVertex (phaseFugacity θ) ξ η (.inl i)):
    ∃u v:J,u≠v∧edgeNum (phaseFugacity θ) (ξ i) (η u)=0∧
      edgeDen (phaseFugacity θ) (ξ i) (η v)=0∧
      ∀j∈(univ\{u,v}:Finset J),regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  let Y:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨u,N⟩,⟨v,D⟩⟩:=active_lower_row_zero_and_pole Rows ny nt nx nz a
  have ne:u≠v:=fun E=>principal_zero_pole_separation P (nx i) ⟨N,E.symm▸D⟩
  have F:= (component_mem_lower_iff nx).mp hi
  have Cu:= (actual_singular_edge_same_component ny (fun G=>G.1 N)).symm.trans F
  have Cv:= (actual_singular_edge_same_component ny (fun G=>G.2 D)).symm.trans F
  have U':({u,v}:Finset J)=upperComponent Y ξ η c:=by
    apply eq_of_subset_of_card_le
    · intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact (component_mem_upper_iff nz).mpr Cu
      · exact (component_mem_upper_iff nz).mpr Cv
    · rw [card_pair ne,U]
  refine ⟨u,v,ne,N,D,?_⟩
  intro j hj
  rw [U'] at hj
  exact component_lower_exterior ny ξ η c hi hj

theorem active_upper_row_two_lower_component_simple
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){c:Component (phaseFugacity θ) ξ η}
    (L:(lowerComponent (phaseFugacity θ) ξ η c).card=2)
    {j:J}(hj:j∈upperComponent (phaseFugacity θ) ξ η c)
    (a:activeChiralVertex (phaseFugacity θ) ξ η (.inr j)):
    ∃u v:J,u≠v∧edgeNum (phaseFugacity θ) (ξ u) (η j)=0∧
      edgeDen (phaseFugacity θ) (ξ v) (η j)=0∧
      ∀i∈(univ\{u,v}:Finset J),regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  let Y:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨u,N⟩,⟨v,D⟩⟩:=active_upper_row_zero_and_pole Rows ny nt nx nz a
  have ne:u≠v:=fun E=>principal_zero_pole_separation P (nx u) ⟨N,E.symm▸D⟩
  have F:=(component_mem_upper_iff nz).mp hj
  have Cu:=(actual_singular_edge_same_component ny (fun G=>G.1 N)).trans F
  have Cv:=(actual_singular_edge_same_component ny (fun G=>G.2 D)).trans F
  have L':({u,v}:Finset J)=lowerComponent Y ξ η c:=by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (component_mem_lower_iff nx).mpr Cu
      · exact (component_mem_lower_iff nx).mpr Cv
    · rw [card_pair ne,L]
  refine ⟨u,v,ne,N,D,?_⟩
  intro i hi
  rw [L'] at hi
  exact component_upper_exterior ny ξ η c hj hi

#print axioms generic_two_upper_component_repeated_lower
#print axioms generic_two_lower_component_repeated_upper
#print axioms active_lower_row_two_upper_component_simple
#print axioms active_upper_row_two_lower_component_simple
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
