import AdS4CFT3.TwistedABJMSimpleChiralCollisionCycle
import AdS4CFT3.TwistedABJMClosedSquareActualRows
/-! # A genuine four-label collision square occurs at every generic rank-three singular limit
The simple directed cycle extraction retains actual vertex labels.
Under the standard rationally independent principal angles the
cycle length is 4m≤6, hence exactly four, with one edge of
each physical flavor. Alternation gives two distinct lower and
two distinct upper labels and a directed zero-pole checkerboard.
This does not claim that its outside vertices are inactive:
overlapping or attached singular clusters require separate work. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex

theorem rank_three_simple_cycle_four {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{l:ℕ}(C:SimpleChiralCycle (phaseFugacity θ) ξ η l)
    (nx:∀i,ξ i≠0)(ny:∀j,η j≠0):
    l=4∧∀a:Fin 4,labelCount l C.label a=1:=by
  obtain ⟨m,mp,e,M⟩:=independent_principal_cycle_has_equal_counts P A C.positive C.label (C.word_product nx ny)
  have B:=C.bounded
  rw [Fintype.card_fin] at B
  have m1:m=1:=by omega
  exact ⟨by omega,fun a=>by rw [M a,m1]⟩

theorem labels_distinct_of_single_counts {labels:ℕ→Fin 4}{l:ℕ}
    (O:∀a:Fin 4,labelCount l labels a=1){i j:ℕ}(hi:i<l)(hj:j<l)(ne:i≠j):
    labels i≠labels j:=by
  intro h
  have sub:({i,j}:Finset ℕ)⊆(range l).filter (fun t=>labels t=labels i):=by
    intro t ht
    rcases (show t=i∨t=j by simpa using ht) with rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩
    · exact mem_filter.mpr ⟨mem_range.mpr hj,h.symm⟩
  have C:=card_le_card sub
  rw [card_pair ne] at C
  change 2≤labelCount l labels (labels i) at C
  rw [O] at C
  omega

structure ActualFourFlavorSquare(Y:Flavors)(ξ η:Fin 3→ℂ) where
  L:AlternatingSquareLabels 3
  a:Fin 4
  b:Fin 4
  c:Fin 4
  d:Fin 4
  aNumerator:2≤a.val
  cNumerator:2≤c.val
  bDenominator:b.val<2
  dDenominator:d.val<2
  numeratorDistinct:a≠c
  denominatorDistinct:b≠d
  edgeA:edgeNum Y (ξ L.x) (η L.u)=0
  edgeB:edgeDen Y (ξ L.y) (η L.u)=0
  edgeC:edgeNum Y (ξ L.y) (η L.v)=0
  edgeD:edgeDen Y (ξ L.x) (η L.v)=0
  valueA:η L.u=ξ L.x*(Y a)⁻¹
  valueB:ξ L.y=η L.u*(Y b)⁻¹
  valueC:η L.v=ξ L.y*(Y c)⁻¹
  valueD:ξ L.x=η L.v*(Y d)⁻¹

theorem arrow_from_lower_is_upper {Y:Flavors}{ξ η:Fin 3→ℂ}{i:Fin 3}{w:Fin 3⊕Fin 3}
    (H:chiralArrow Y ξ η (.inl i) w):∃j,w=.inr j:=by
  cases w with
  | inl j=>exact H.elim
  | inr j=>exact ⟨j,rfl⟩
theorem arrow_from_upper_is_lower {Y:Flavors}{ξ η:Fin 3→ℂ}{j:Fin 3}{w:Fin 3⊕Fin 3}
    (H:chiralArrow Y ξ η (.inr j) w):∃i,w=.inl i:=by
  cases w with
  | inl i=>exact ⟨i,rfl⟩
  | inr j=>exact H.elim

theorem rank_three_cycle_extract_actual_square {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{l:ℕ}(C:SimpleChiralCycle (phaseFugacity θ) ξ η l)
    (nx:∀i,ξ i≠0)(ny:∀j,η j≠0):
    Nonempty (ActualFourFlavorSquare (phaseFugacity θ) ξ η):=by
  obtain ⟨l4,counts⟩:=rank_three_simple_cycle_four P A C nx ny
  have a0:=C.arrow 0 (by omega)
  have a1:=C.arrow 1 (by omega)
  have a2:=C.arrow 2 (by omega)
  have a3:=C.arrow 3 (by omega)
  have v0:=C.valueStep 0 (by omega)
  have v1:=C.valueStep 1 (by omega)
  have v2:=C.valueStep 2 (by omega)
  have v3:=C.valueStep 3 (by omega)
  have o0:=C.orientation 0 (by omega)
  have o1:=C.orientation 1 (by omega)
  have o2:=C.orientation 2 (by omega)
  have o3:=C.orientation 3 (by omega)
  have close:C.v 4=C.v 0:=by rw [←l4,C.closed]
  have d02:C.label 0≠C.label 2:=labels_distinct_of_single_counts counts (by omega) (by omega) (by decide)
  have d13:C.label 1≠C.label 3:=labels_distinct_of_single_counts counts (by omega) (by omega) (by decide)
  rw [close] at a3 v3
  cases h:C.v 0 with
  | inl i=>
    rw [h] at a0 a3 v0 v3 o0
    obtain ⟨u,hu⟩:=arrow_from_lower_is_upper a0
    rw [hu] at a0 a1 v0 v1 o1
    obtain ⟨j,hj⟩:=arrow_from_upper_is_lower a1
    rw [hj] at a1 a2 v1 v2 o2
    obtain ⟨v,hv⟩:=arrow_from_lower_is_upper a2
    rw [hv] at a2 a3 v2 v3 o3
    have ij:i≠j:=fun e=> (by decide:(0:ℕ)≠2)
      (C.simple 0 2 (by omega) (by omega) (by rw [h,hj,e]))
    have uv:u≠v:=fun e=> (by decide:(1:ℕ)≠3)
      (C.simple 1 3 (by omega) (by omega) (by rw [hu,hv,e]))
    exact ⟨⟨⟨i,j,u,v,ij,uv⟩,C.label 0,C.label 1,C.label 2,C.label 3,
      o0,o2,o1,o3,d02,d13,a0,a1,a2,a3,v0,v1,v2,v3⟩⟩
  | inr v=>
    rw [h] at a0 a3 v0 v3 o0
    obtain ⟨i,hi⟩:=arrow_from_upper_is_lower a0
    rw [hi] at a0 a1 v0 v1 o1
    obtain ⟨u,hu⟩:=arrow_from_lower_is_upper a1
    rw [hu] at a1 a2 v1 v2 o2
    obtain ⟨j,hj⟩:=arrow_from_upper_is_lower a2
    rw [hj] at a2 a3 v2 v3 o3
    have ij:i≠j:=fun e=> (by decide:(1:ℕ)≠3)
      (C.simple 1 3 (by omega) (by omega) (by rw [hi,hj,e]))
    have uv:u≠v:=fun e=> (by decide:(2:ℕ)≠0)
      (C.simple 2 0 (by omega) (by omega) (by rw [hu,h,e]))
    exact ⟨⟨⟨i,j,u,v,ij,uv⟩,C.label 1,C.label 2,C.label 3,C.label 0,
      o1,o3,o2,o0,d13,d02.symm,a1,a2,a3,a0,v1,v2,v3,v0⟩⟩

theorem generic_rank_three_actual_chiral_square {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (H:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(ny:∀j,η j≠0)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    Nonempty (ActualFourFlavorSquare (phaseFugacity θ) ξ η):=by
  obtain ⟨l,⟨C⟩⟩:=every_finite_chiral_singularity_has_simple_cycle H (phaseFugacity_nonzero θ) nt nx ny singular
  exact rank_three_cycle_extract_actual_square P A C nx ny

#print axioms generic_rank_three_actual_chiral_square
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
