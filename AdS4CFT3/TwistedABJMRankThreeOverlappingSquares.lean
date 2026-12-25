import AdS4CFT3.TwistedABJMRankThreeExteriorPairSingular
import AdS4CFT3.TwistedABJMGenericChiralClosedWalkLength
/-! # A second rank-three square must share a directed edge
For a true finite nonzero generic principal rank-three limit,
start with an actual four-flavor square and its two exterior
labels. If their mutual link is singular, the finite row
zero/pole criteria give opposite oriented links from the
exterior labels into the old square. They cannot pair along
the three-step route inside the old square, because that would
form a forbidden six-edge closed directed walk. Therefore
they form a second directed square sharing one directed edge
with the first. This is an exact incidence constraint, not a
claim of existence or a complete resolution of the
overlapping-square physical limit. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem six_chiral_edges_forbidden {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (v0 v1 v2 v3 v4 v5:Fin 3⊕Fin 3)
    (E0:chiralArrow (phaseFugacity θ) ξ η v0 v1)
    (E1:chiralArrow (phaseFugacity θ) ξ η v1 v2)
    (E2:chiralArrow (phaseFugacity θ) ξ η v2 v3)
    (E3:chiralArrow (phaseFugacity θ) ξ η v3 v4)
    (E4:chiralArrow (phaseFugacity θ) ξ η v4 v5)
    (E5:chiralArrow (phaseFugacity θ) ξ η v5 v0):False:=by
  let v(n:ℕ):Fin 3⊕Fin 3:=
    match n with | 0=>v0 | 1=>v1 | 2=>v2 | 3=>v3 | 4=>v4 | 5=>v5 | _=>v0
  apply generic_principal_no_six_edge_chiral_walk P A nx nz v rfl
  intro i hi
  interval_cases i
  · exact E0
  · exact E1
  · exact E2
  · exact E3
  · exact E4
  · exact E5

theorem actual_rank_three_exterior_singularity_shared_square
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (Q:ActualFourFlavorSquare (phaseFugacity θ) ξ η)
    {e f:Fin 3}(E:(univ\{Q.L.x,Q.L.y}:Finset (Fin 3))={e})
    (F:(univ\{Q.L.u,Q.L.v}:Finset (Fin 3))={f})
    (singular:¬regularEdge (phaseFugacity θ) (ξ e) (η f)):
    let Y:=phaseFugacity θ
    (edgeNum Y (ξ e) (η f)=0∧∃i j:Fin 3,
      ((i=Q.L.x∧j=Q.L.u)∨(i=Q.L.y∧j=Q.L.v))∧
      edgeDen Y (ξ i) (η f)=0∧edgeNum Y (ξ i) (η j)=0∧edgeDen Y (ξ e) (η j)=0)∨
    (edgeDen Y (ξ e) (η f)=0∧∃i j:Fin 3,
      ((i=Q.L.x∧j=Q.L.v)∨(i=Q.L.y∧j=Q.L.u))∧
      edgeNum Y (ξ i) (η f)=0∧edgeDen Y (ξ i) (η j)=0∧edgeNum Y (ξ e) (η j)=0):=by
  let Y:=phaseFugacity θ
  have ny:∀a,Y a≠0:=phaseFugacity_nonzero θ
  simp only [regularEdge,not_and_or,not_ne_iff] at singular
  rcases singular with N|D
  · left
    refine ⟨N,?_⟩
    obtain ⟨_,⟨j,Dj⟩⟩:=active_lower_row_zero_and_pole R ny nt nx nz
      (show activeChiralVertex Y ξ η (.inl e) from ⟨.inr f,Or.inl N⟩)
    obtain ⟨_,⟨i,Di⟩⟩:=active_upper_row_zero_and_pole R ny nt nx nz
      (show activeChiralVertex Y ξ η (.inr f) from ⟨.inl e,Or.inr N⟩)
    have nj:j≠f:=fun h=>principal_zero_pole_separation P (nx e) ⟨N,h ▸ Dj⟩
    have ni:i≠e:=fun h=>principal_zero_pole_separation P (nx e) ⟨N,h ▸ Di⟩
    rcases rank_three_pair_complement_cases E i with rfl|rfl|H
    · rcases rank_three_pair_complement_cases F j with rfl|rfl|H
      · exact ⟨Q.L.x,Q.L.u,Or.inl ⟨rfl,rfl⟩,Di,Q.edgeA,Dj⟩
      · exact False.elim (six_chiral_edges_forbidden P A nx nz
          (.inl e) (.inr f) (.inl Q.L.x) (.inr Q.L.u) (.inl Q.L.y) (.inr Q.L.v)
          N Di Q.edgeA Q.edgeB Q.edgeC Dj)
      · exact False.elim (nj H)
    · rcases rank_three_pair_complement_cases F j with rfl|rfl|H
      · exact False.elim (six_chiral_edges_forbidden P A nx nz
          (.inl e) (.inr f) (.inl Q.L.y) (.inr Q.L.v) (.inl Q.L.x) (.inr Q.L.u)
          N Di Q.edgeC Q.edgeD Q.edgeA Dj)
      · exact ⟨Q.L.y,Q.L.v,Or.inr ⟨rfl,rfl⟩,Di,Q.edgeC,Dj⟩
      · exact False.elim (nj H)
    · exact False.elim (ni H)
  · right
    refine ⟨D,?_⟩
    obtain ⟨⟨j,Nj⟩,_⟩:=active_lower_row_zero_and_pole R ny nt nx nz
      (show activeChiralVertex Y ξ η (.inl e) from ⟨.inr f,Or.inr D⟩)
    obtain ⟨⟨i,Ni⟩,_⟩:=active_upper_row_zero_and_pole R ny nt nx nz
      (show activeChiralVertex Y ξ η (.inr f) from ⟨.inl e,Or.inl D⟩)
    have nj:j≠f:=fun h=>principal_zero_pole_separation P (nx e) ⟨h ▸ Nj,D⟩
    have ni:i≠e:=fun h=>principal_zero_pole_separation P (nx e) ⟨h ▸ Ni,D⟩
    rcases rank_three_pair_complement_cases E i with rfl|rfl|H
    · rcases rank_three_pair_complement_cases F j with rfl|rfl|H
      · exact False.elim (six_chiral_edges_forbidden P A nx nz
          (.inr f) (.inl e) (.inr Q.L.u) (.inl Q.L.y) (.inr Q.L.v) (.inl Q.L.x)
          D Nj Q.edgeB Q.edgeC Q.edgeD Ni)
      · exact ⟨Q.L.x,Q.L.v,Or.inl ⟨rfl,rfl⟩,Ni,Q.edgeD,Nj⟩
      · exact False.elim (nj H)
    · rcases rank_three_pair_complement_cases F j with rfl|rfl|H
      · exact ⟨Q.L.y,Q.L.u,Or.inr ⟨rfl,rfl⟩,Ni,Q.edgeB,Nj⟩
      · exact False.elim (six_chiral_edges_forbidden P A nx nz
          (.inr f) (.inl e) (.inr Q.L.v) (.inl Q.L.x) (.inr Q.L.u) (.inl Q.L.y)
          D Nj Q.edgeD Q.edgeA Q.edgeB Ni)
      · exact False.elim (nj H)
    · exact False.elim (ni H)

#print axioms actual_rank_three_exterior_singularity_shared_square
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
