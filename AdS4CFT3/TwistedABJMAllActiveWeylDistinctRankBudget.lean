import AdS4CFT3.TwistedABJMFiniteChiralComponentImbalance
import AdS4CFT3.TwistedABJMTwoNodeComponentWeyl
/-! # Weyl-distinct fully active finite chiral limit requires rank at least seven

At generic principal angles, an unbalanced component with
two labels on one node has repeated holonomies on the other.
If the whole finite limiting pair of spectra is injective, any
unbalanced component therefore contains at least three labels
on each node. Exact finite-box Cartan conservation forces
oppositely imbalanced components. Their smaller node ranks
are at least three and larger ranks at least four, so their
combined rank at each gauge node is at least seven. Other
fully active components contribute at least two per node.
This improves the no-Weyl-assumption rank budget by two,
without assuming a square decomposition or a limiting handle. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem generic_active_unbalanced_component_mins_three
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (IX:Function.Injective ξ)(IZ:Function.Injective η)
    {c:Component (phaseFugacity θ) ξ η}
    (B:(lowerComponent (phaseFugacity θ) ξ η c).card≠(upperComponent (phaseFugacity θ) ξ η c).card):
    3≤(lowerComponent (phaseFugacity θ) ξ η c).card∧
      3≤(upperComponent (phaseFugacity θ) ξ η c).card:=by
  have G:=all_active_components_minimum_rank P nt Rows nx nz H c
  constructor
  · by_contra! F
    have L:(lowerComponent (phaseFugacity θ) ξ η c).card=2:=by omega
    have U:=generic_two_lower_component_upper_card_le_two_of_inj P A nt Rows nx nz L (fun i _=>H (.inr i)) IZ
    omega
  · by_contra! F
    have U:(upperComponent (phaseFugacity θ) ξ η c).card=2:=by omega
    have L:=generic_two_upper_component_lower_card_le_two_of_inj P A nt Rows nx nz U (fun i _=>H (.inl i)) IX
    omega

theorem two_component_surplus_rank_budget {C:Type*}[Fintype C]
    (f:C→ℕ)(N:ℕ)(E:(∑c:C,f c)=N)(B:∀c,2≤f c)
    {c d:C}(ne:c≠d)(H:4≤f c)(K:3≤f d):2*Fintype.card C+3≤N:=by
  have G:∀j:C,2+(if j=c then 2 else 0)+(if j=d then 1 else 0)≤f j:=by
    intro j
    by_cases J:j=c
    · subst j;simp [ne];omega
    · by_cases T:j=d
      · subst j;simp [ne.symm];omega
      · simp [J,T,B j]
  calc
    _=∑j:C,(2+(if j=c then 2 else 0)+(if j=d then 1 else 0)):=by
      simp [sum_add_distrib,Finset.sum_ite_eq',Nat.mul_comm]
    _≤∑j:C,f j:=sum_le_sum (fun j _=>G j)
    _=N:=E

theorem generic_all_active_Weyl_distinct_nonresonant_rank_budget
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J))
    (IX:Function.Injective ξ)(IZ:Function.Injective η):
    7≤Fintype.card J∧
      2*Fintype.card (Component (phaseFugacity θ) ξ η)+3≤Fintype.card J:=by
  let Y:=phaseFugacity θ
  obtain ⟨⟨c,L⟩,⟨d,U⟩⟩:=finite_nonresonant_opposite_component_imbalances
    (phaseFugacity_nonzero θ) nx nz det NR
  have ne:c≠d:=by intro E;rw [E] at L;omega
  have C:=generic_active_unbalanced_component_mins_three P A nt Rows nx nz H IX IZ (ne_of_gt L)
  have D:=generic_active_unbalanced_component_mins_three P A nt Rows nx nz H IX IZ (ne_of_lt U)
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have E:(∑v:Component Y ξ η,(lowerComponent Y ξ η v).card)=Fintype.card J:=by
    rw [lower_component_card,X,card_univ]
  have B:=all_active_components_minimum_rank P nt Rows nx nz H
  have H4:4≤(lowerComponent (phaseFugacity θ) ξ η c).card:=by omega
  have S:2*Fintype.card (Component (phaseFugacity θ) ξ η)+3≤Fintype.card J:=
    two_component_surplus_rank_budget _ _ E (fun v=>(B v).1) ne H4 D.1
  have T:=all_active_nonresonant_component_rank_budget P nt Rows nx nz H det NR
  exact ⟨by omega,S⟩

theorem generic_all_active_rank_at_most_six_requires_Weyl
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)(Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J))
    (N:Fintype.card J≤6):¬Function.Injective ξ∨¬Function.Injective η:=by
  by_contra! B
  have T:=generic_all_active_Weyl_distinct_nonresonant_rank_budget P A nt Rows nx nz H det NR B.1 B.2
  omega

#print axioms generic_all_active_Weyl_distinct_nonresonant_rank_budget
#print axioms generic_all_active_rank_at_most_six_requires_Weyl
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
