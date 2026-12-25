import AdS4CFT3.TwistedABJMRankThreeActualChiralSquare
/-! # Rank-three simple square exhausts the isolated four-active-vertex case
Any actual four-flavor directed square uses four distinct
active chiral vertices. If the complete limiting collision
graph has at most four active vertices, these are all of
them. In that case every edge to either of the remaining
outside labels is genuinely matter-regular. A fifth or sixth
active vertex is precisely the remaining non-isolated case,
not silently discarded in the square reduction. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

def chiralActiveSet(Y:Flavors)(ξ η:Fin 3→ℂ):Finset (Fin 3⊕Fin 3):=
  univ.filter (activeChiralVertex Y ξ η)

theorem mem_chiralActiveSet {Y:Flavors}{ξ η:Fin 3→ℂ}{v:Fin 3⊕Fin 3}:
    v∈chiralActiveSet Y ξ η↔activeChiralVertex Y ξ η v:=by
  simp [chiralActiveSet]

namespace ActualFourFlavorSquare
variable {Y:Flavors}{ξ η:Fin 3→ℂ}(Q:ActualFourFlavorSquare Y ξ η)

def vertices:Finset (Fin 3⊕Fin 3):=
  {.inl Q.L.x,.inl Q.L.y,.inr Q.L.u,.inr Q.L.v}

theorem vertices_card:Q.vertices.card=4:=by
  unfold vertices
  simp [Q.L.lowerDistinct,Q.L.upperDistinct]

theorem vertices_active:Q.vertices⊆chiralActiveSet Y ξ η:=by
  intro w hw
  have W:w=.inl Q.L.x∨w=.inl Q.L.y∨w=.inr Q.L.u∨w=.inr Q.L.v:=by simpa [vertices] using hw
  apply mem_chiralActiveSet.mpr
  rcases W with rfl|rfl|rfl|rfl
  · exact ⟨.inr Q.L.u,Or.inl Q.edgeA⟩
  · exact ⟨.inr Q.L.v,Or.inl Q.edgeC⟩
  · exact ⟨.inl Q.L.y,Or.inl Q.edgeB⟩
  · exact ⟨.inl Q.L.x,Or.inl Q.edgeD⟩

theorem all_active_vertices_eq_square (H:(chiralActiveSet Y ξ η).card≤4):
    chiralActiveSet Y ξ η=Q.vertices:=
  (eq_of_subset_of_card_le Q.vertices_active (by rw [Q.vertices_card];exact H)).symm

theorem outside_lower_regular (H:(chiralActiveSet Y ξ η).card≤4)
    {i:Fin 3}(hi:i∈univ\{Q.L.x,Q.L.y})(j:Fin 3):
    regularEdge Y (ξ i) (η j):=by
  by_contra Bad
  have S:activeChiralVertex Y ξ η (.inl i):=by
    simp only [regularEdge,not_and_or,not_ne_iff] at Bad
    exact ⟨.inr j,Bad⟩
  have M:=mem_chiralActiveSet.mpr S
  rw [Q.all_active_vertices_eq_square H] at M
  have D:i=Q.L.x∨i=Q.L.y:=by simpa [vertices] using M
  exact (mem_sdiff.mp hi).2 (by simpa using D)

theorem outside_upper_regular (H:(chiralActiveSet Y ξ η).card≤4)
    {j:Fin 3}(hj:j∈univ\{Q.L.u,Q.L.v})(i:Fin 3):
    regularEdge Y (ξ i) (η j):=by
  by_contra Bad
  have S:activeChiralVertex Y ξ η (.inr j):=by
    simp only [regularEdge,not_and_or,not_ne_iff] at Bad
    exact ⟨.inl i,Bad.elim Or.inr Or.inl⟩
  have M:=mem_chiralActiveSet.mpr S
  rw [Q.all_active_vertices_eq_square H] at M
  have D:j=Q.L.u∨j=Q.L.v:=by simpa [vertices] using M
  exact (mem_sdiff.mp hj).2 (by simpa using D)

#print axioms all_active_vertices_eq_square
end ActualFourFlavorSquare
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
