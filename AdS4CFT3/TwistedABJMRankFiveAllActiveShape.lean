import AdS4CFT3.TwistedABJMAllActiveWeylDistinctRankBudget
/-! # First possible fully active finite boundary: rank five shape

At rank five the finite-box nonresonant actual component
bound gives precisely two connected components. Their node
counts are fixed to (3,2) and (2,3), because both sides have
total rank five and each component has at least two labels
on each node. On generic principal phases both of the larger
three-label sides must contain a repeated coordinate.
This determines a compulsory double Weyl degeneration for
any fully active rank-five true finite nonzero limit. It does
not construct a regular branch approaching such a boundary,
and says nothing against partially active boundary graphs. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem sum_two_components_of_card_two {C:Type*}[Fintype C]
    {c d:C}(ne:c≠d)(T:Fintype.card C=2)(f:C→ℕ):
    (∑j:C,f j)=f c+f d:=by
  have U:({c,d}:Finset C)=univ:=by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_pair ne,T]
  rw [←U,sum_pair ne]

theorem actual_rank_five_all_active_component_shape
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J))
    (N:Fintype.card J=5):
    let Y:=phaseFugacity θ
    ∃c d:Component Y ξ η,c≠d∧(∀v:Component Y ξ η,v=c∨v=d)∧
      (lowerComponent Y ξ η c).card=3∧(upperComponent Y ξ η c).card=2∧
      (lowerComponent Y ξ η d).card=2∧(upperComponent Y ξ η d).card=3:=by
  dsimp only
  let Y:=phaseFugacity θ
  have C:=all_active_nonresonant_component_rank_budget P nt Rows nx nz H det NR
  have CN:Fintype.card (Component (phaseFugacity θ) ξ η)=2:=by omega
  obtain ⟨⟨c,L⟩,⟨d,U⟩⟩:=finite_nonresonant_opposite_component_imbalances
    (phaseFugacity_nonzero θ) nx nz det NR
  have ne:c≠d:=by intro E;rw [E] at L;omega
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  have LS:(∑v:Component Y ξ η,(lowerComponent Y ξ η v).card)=5:=by
    rw [lower_component_card,X,card_univ,N]
  have US:(∑v:Component Y ξ η,(upperComponent Y ξ η v).card)=5:=by
    rw [upper_component_card,Z,card_univ,N]
  have LC:(lowerComponent Y ξ η c).card+(lowerComponent Y ξ η d).card=5:=
    (sum_two_components_of_card_two ne CN _).symm.trans LS
  have UC:(upperComponent Y ξ η c).card+(upperComponent Y ξ η d).card=5:=
    (sum_two_components_of_card_two ne CN _).symm.trans US
  have B:=all_active_components_minimum_rank P nt Rows nx nz H
  have Bc:=B c
  have Bd:=B d
  change (upperComponent Y ξ η c).card<(lowerComponent Y ξ η c).card at L
  change (lowerComponent Y ξ η d).card<(upperComponent Y ξ η d).card at U
  change 2≤(lowerComponent Y ξ η c).card∧2≤(upperComponent Y ξ η c).card at Bc
  change 2≤(lowerComponent Y ξ η d).card∧2≤(upperComponent Y ξ η d).card at Bd
  have V:({c,d}:Finset (Component Y ξ η))=univ:=by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_pair ne]
    exact CN.le
  have LL:(lowerComponent Y ξ η c).card=3:=by omega
  have LU:(upperComponent Y ξ η c).card=2:=by omega
  have UL:(lowerComponent Y ξ η d).card=2:=by omega
  have UU:(upperComponent Y ξ η d).card=3:=by omega
  refine ⟨c,d,ne,?_,LL,LU,UL,UU⟩
  intro v
  have S:v∈({c,d}:Finset (Component Y ξ η)):=by rw [V];simp
  simpa using S

theorem generic_rank_five_all_active_both_Weyl_degenerate
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J))
    (N:Fintype.card J=5):¬Function.Injective ξ∧¬Function.Injective η:=by
  obtain ⟨c,d,_,_,Lc,Uc,Ld,Ud⟩:=actual_rank_five_all_active_component_shape P nt Rows nx nz H det NR N
  constructor
  · intro I
    have T:=generic_two_upper_component_lower_card_le_two_of_inj P A nt Rows nx nz Uc (fun i _=>H (.inl i)) I
    omega
  · intro I
    have T:=generic_two_lower_component_upper_card_le_two_of_inj P A nt Rows nx nz Ld (fun i _=>H (.inr i)) I
    omega

#print axioms actual_rank_five_all_active_component_shape
#print axioms generic_rank_five_all_active_both_Weyl_degenerate
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
