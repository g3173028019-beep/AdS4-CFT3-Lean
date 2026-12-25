import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
import AdS4CFT3.TwistedABJMFiniteBalancedComponentsResonance
/-! # Each fully active finite chiral component has at least two roots per node
At a genuine finite nonzero principal limit, every active gauge
label has numerator and denominator neighbors. The principal
matter-divisor separation ensures they are distinct labels.
If all labels are active, every true singular component therefore
contains at least two lower and two upper gauge labels, even
without Weyl distinctness or generic chemical phases. Combining
the exact component fiber cardinality partition with the
finite-box Cartan resonance excludes fully active finite
singular limits at ranks up to four, and constrains every
higher-rank completely active graph. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem actual_singular_edge_same_component {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}
    {i j:J}(H:¬regularEdge Y (ξ i) (η j)):
    component Y ξ η (.inl i)=component Y ξ η (.inr j):=
  singular_pairs_same_component ((all_actual_divisors Y ny _ _).mp H)

theorem lower_active_component_upper_card_ge_two
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {i:J}(a:activeChiralVertex (phaseFugacity θ) ξ η (.inl i)):
    2≤(upperComponent (phaseFugacity θ) ξ η (component (phaseFugacity θ) ξ η (.inl i))).card:=by
  let Y:=phaseFugacity θ
  let c:=component Y ξ η (.inl i)
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨j,N⟩,⟨h,D⟩⟩:=active_lower_row_zero_and_pole Rows ny nt nx nz a
  have ne:j≠h:=fun H=>principal_zero_pole_separation P (nx i) ⟨N,H.symm ▸ D⟩
  have CJ:component Y ξ η (.inr j)=c:=(actual_singular_edge_same_component ny (fun H=>H.1 N)).symm
  have K:component Y ξ η (.inr h)=c:=(actual_singular_edge_same_component ny (fun H=>H.2 D)).symm
  have U:j∈upperComponent Y ξ η c:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nz j⟩,CJ⟩
  have V:h∈upperComponent Y ξ η c:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nz h⟩,K⟩
  have B:({j,h}:Finset J)⊆upperComponent Y ξ η c:=by intro v m;simp only [mem_insert,mem_singleton] at m;rcases m with rfl|rfl <;>assumption
  exact (card_pair ne).symm.le.trans (card_le_card B)

theorem upper_active_component_lower_card_ge_two
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {j:J}(a:activeChiralVertex (phaseFugacity θ) ξ η (.inr j)):
    2≤(lowerComponent (phaseFugacity θ) ξ η (component (phaseFugacity θ) ξ η (.inr j))).card:=by
  let Y:=phaseFugacity θ
  let c:=component Y ξ η (.inr j)
  have ny:=phaseFugacity_nonzero θ
  obtain ⟨⟨i,N⟩,⟨h,D⟩⟩:=active_upper_row_zero_and_pole Rows ny nt nx nz a
  have ne:i≠h:=fun H=>principal_zero_pole_separation P (nx i) ⟨N,H.symm ▸ D⟩
  have I:component Y ξ η (.inl i)=c:=actual_singular_edge_same_component ny (fun H=>H.1 N)
  have K:component Y ξ η (.inl h)=c:=actual_singular_edge_same_component ny (fun H=>H.2 D)
  have U:i∈lowerComponent Y ξ η c:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nx i⟩,I⟩
  have V:h∈lowerComponent Y ξ η c:=mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nx h⟩,K⟩
  have B:({i,h}:Finset J)⊆lowerComponent Y ξ η c:=by intro v m;simp only [mem_insert,mem_singleton] at m;rcases m with rfl|rfl <;>assumption
  exact (card_pair ne).symm.le.trans (card_le_card B)

theorem all_active_components_minimum_rank
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v):
    ∀c:Component (phaseFugacity θ) ξ η,
      2≤(lowerComponent (phaseFugacity θ) ξ η c).card∧
      2≤(upperComponent (phaseFugacity θ) ξ η c).card:=by
  let Y:=phaseFugacity θ
  have ny:=phaseFugacity_nonzero θ
  intro c
  obtain ⟨v,E⟩:=Quotient.exists_rep c
  change component Y ξ η v=c at E
  subst c
  rcases v with i|j
  · have U:=lower_active_component_upper_card_ge_two P nt Rows nx nz (H (.inl i))
    obtain ⟨⟨j,N⟩,_⟩:=active_lower_row_zero_and_pole Rows ny nt nx nz (H (.inl i))
    have J:=actual_singular_edge_same_component ny (fun G=>G.1 N)
    have L:=upper_active_component_lower_card_ge_two P nt Rows nx nz (H (.inr j))
    rw [←J] at L
    exact ⟨L,U⟩
  · have L:=upper_active_component_lower_card_ge_two P nt Rows nx nz (H (.inr j))
    obtain ⟨⟨i,N⟩,_⟩:=active_upper_row_zero_and_pole Rows ny nt nx nz (H (.inr j))
    have I:=actual_singular_edge_same_component ny (fun G=>G.1 N)
    have U:=lower_active_component_upper_card_ge_two P nt Rows nx nz (H (.inl i))
    rw [I] at U
    exact ⟨L,U⟩

#print axioms all_active_components_minimum_rank
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
