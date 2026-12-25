import AdS4CFT3.TwistedABJMFiniteChiralComponentMinimumRank
/-! # Opposite component imbalances and rank obstruction at finite singular limits
Exact global Cartan conservation on the finite-box nonresonant
domain forbids all divisor components being balanced. Equality
of total lower and upper rank means every positive imbalance
must be accompanied by a negative one, rather than only one
exceptional component. If all vertices are chiral-active,
each such component has at least two labels per node, and
the strictly larger count at one component adds at least one
to the minimum total rank. Thus a completely active graph
must have at least two components and rank at least
2 times the number of components plus one. This controls
genuine noncompactness/chiral boundary combinatorics without
assuming Weyl distinctness or a particular defect multiplicity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem equal_total_opposite_imbalances {C:Type*}[Fintype C](f g:C→ℕ)
    (E:(∑c:C,f c)=∑c:C,g c)(H:∃c,f c≠g c):
    (∃c,g c<f c)∧(∃d,f d<g d):=by
  obtain ⟨c,ne⟩:=H
  rcases lt_or_gt_of_ne ne with L|L
  · refine ⟨?_,⟨c,L⟩⟩
    by_contra! G
    have T:(∑d:C,f d)<∑d:C,g d:=
      sum_lt_sum (fun d _=>G d) ⟨c,mem_univ c,L⟩
    rw [E] at T
    exact lt_irrefl _ T
  · refine ⟨⟨c,L⟩,?_⟩
    by_contra! G
    have T:(∑d:C,g d)<∑d:C,f d:=
      sum_lt_sum (fun d _=>G d) ⟨c,mem_univ c,L⟩
    rw [E] at T
    exact lt_irrefl _ T

theorem minimum_component_total_with_surplus {C:Type*}[Fintype C]
    (f:C→ℕ)(N:ℕ)(E:(∑c:C,f c)=N)(B:∀c,2≤f c)(H:∃c,2<f c):
    2*Fintype.card C+1≤N:=by
  obtain ⟨c,h⟩:=H
  have A:∀j:C,2+(if j=c then 1 else 0)≤f j:=by
    intro j;split_ifs with J
    · rw [J];omega
    · simpa using B j
  calc
    _=∑j:C,(2+(if j=c then 1 else 0)):=by simp [sum_add_distrib,Finset.sum_ite_eq',Nat.mul_comm]
    _≤∑j:C,f j:=sum_le_sum (fun j _=>A j)
    _=N:=E

variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]
theorem finite_nonresonant_opposite_component_imbalances
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    {τ:ℂ}{k:ℕ}(det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance Y τ k (Fintype.card J)):
    (∃c:Component Y ξ η,(upperComponent Y ξ η c).card<(lowerComponent Y ξ η c).card)∧
    (∃d:Component Y ξ η,(lowerComponent Y ξ η d).card<(upperComponent Y ξ η d).card):=by
  have H:=finite_nonresonance_requires_unbalanced_component ny NR ξ η nx nz det
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  have E:(∑c:Component Y ξ η,(lowerComponent Y ξ η c).card)=
      ∑c:Component Y ξ η,(upperComponent Y ξ η c).card:=by
    rw [lower_component_card,upper_component_card,X,Z]
  exact equal_total_opposite_imbalances _ _ E H

theorem all_active_nonresonant_component_rank_budget
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J)):
    2≤Fintype.card (Component (phaseFugacity θ) ξ η)∧
      2*Fintype.card (Component (phaseFugacity θ) ξ η)+1≤Fintype.card J:=by
  let Y:=phaseFugacity θ
  have C:=all_active_components_minimum_rank P nt Rows nx nz H
  obtain ⟨⟨c,L⟩,⟨d,U⟩⟩:=finite_nonresonant_opposite_component_imbalances
    (phaseFugacity_nonzero θ) nx nz det NR
  have ne:c≠d:=by intro h;rw [h] at L;omega
  have B:2≤Fintype.card (Component Y ξ η):=by
    have M:=card_le_card (subset_univ ({c,d}:Finset (Component Y ξ η)))
    rw [card_pair ne,card_univ] at M
    exact M
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have A:(∑v:Component Y ξ η,(lowerComponent Y ξ η v).card)=Fintype.card J:=by
    rw [lower_component_card,X,card_univ]
  have more:∃v:Component Y ξ η,2<(lowerComponent Y ξ η v).card:=⟨c,(C c).2.trans_lt L⟩
  exact ⟨B,minimum_component_total_with_surplus _ _ A (fun v=>(C v).1) more⟩

#print axioms finite_nonresonant_opposite_component_imbalances
#print axioms all_active_nonresonant_component_rank_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
