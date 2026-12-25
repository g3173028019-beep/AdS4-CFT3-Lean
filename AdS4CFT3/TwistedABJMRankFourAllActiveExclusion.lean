import AdS4CFT3.TwistedABJMFiniteChiralComponentMinimumRank
/-! # No completely active rank-four singular graph on the physical nonresonant box
Every component of a fully active true finite principal chiral
graph has at least two lower and two upper labels. If the
entire rank is at most four, either there is only one component,
or any component must have exactly two labels at each node.
In both cases all components are balanced. Exact Cartan
conservation forces the existing bounded degree resonance.
Therefore no such fully active finite nonzero limit occurs
in the nonresonant box (including rank four and possible
same-node repeated roots), for arbitrary topological fugacity.
This does not exclude partially active graphs or higher-rank
unbalanced components. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {C:Type*}[Fintype C]

theorem equal_small_totals_of_component_minimum
    (f g:C→ℕ)(N:ℕ)(hn:N≤4)
    (F:(∑c:C,f c)=N)(G:(∑c:C,g c)=N)
    (hf:∀c,2≤f c)(hg:∀c,2≤g c):
    ∀c,f c=g c:=by
  intro c
  by_cases H:∀d:C,d=c
  · have S:(∑d:C,f d)=f c:=by
      apply sum_eq_single c
      · intro d _ ne;exact False.elim (ne (H d))
      · simp
    have T:(∑d:C,g d)=g c:=by
      apply sum_eq_single c
      · intro d _ ne;exact False.elim (ne (H d))
      · simp
    exact (S.symm.trans F).trans (G.symm.trans T)
  · push_neg at H
    obtain ⟨d,ne⟩:=H
    have A:f c+f d≤N:=by
      rw [←sum_pair ne.symm,←F]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>Nat.zero_le _)
    have B:g c+g d≤N:=by
      rw [←sum_pair ne.symm,←G]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>Nat.zero_le _)
    have L:=hf c
    have L':=hf d
    have U:=hg c
    have U':=hg d
    omega

variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]
theorem all_active_rank_at_most_four_components_balanced
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (N:Fintype.card J≤4)(H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v):
    ∀c:Component (phaseFugacity θ) ξ η,
      (lowerComponent (phaseFugacity θ) ξ η c).card=(upperComponent (phaseFugacity θ) ξ η c).card:=by
  let Y:=phaseFugacity θ
  have C:=all_active_components_minimum_rank P nt Rows nx nz H
  have X:activeLower ξ=univ:=by ext i;simp [activeLower,nx]
  have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
  have L:(∑c:Component Y ξ η,(lowerComponent Y ξ η c).card)=Fintype.card J:=by
    rw [lower_component_card,X,card_univ]
  have U:(∑c:Component Y ξ η,(upperComponent Y ξ η c).card)=Fintype.card J:=by
    rw [upper_component_card,Z,card_univ]
  exact equal_small_totals_of_component_minimum _ _ _ N L U (fun c=>(C c).1) (fun c=>(C c).2)

theorem all_active_rank_at_most_four_nonresonant_impossible
    {θ:Angles}(P:principalAngles θ){ξ η:J→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (N:Fintype.card J≤4)(H:∀v:J⊕J,activeChiralVertex (phaseFugacity θ) ξ η v)
    (det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card J)):False:=
  NR (original_finite_balanced_components_forces_bounded_resonance (phaseFugacity_nonzero θ)
    ξ η nx nz (all_active_rank_at_most_four_components_balanced P nt Rows nx nz N H) det)

#print axioms all_active_rank_at_most_four_nonresonant_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
