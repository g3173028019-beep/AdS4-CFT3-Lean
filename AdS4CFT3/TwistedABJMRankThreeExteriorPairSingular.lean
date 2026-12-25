import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
/-! # In the six-active distinct case the two exterior labels are linked
At generic principal angles, suppose all six rank-three labels
are matter-active at a true finite nonzero limit, and the lower
node remains Weyl-distinct. For any actual four-flavor square,
the remaining lower root is active. If its edge to the remaining
upper root were regular, it could only have its required zero
and pole at the two upper square vertices. The exact attached
vertex obstruction would force a same-node collision.
Thus the exterior mutual edge itself must be singular. This
is a necessary structural constraint for the overlapping
six-active case, not an exclusion of that case. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem all_active_rank_three_distinct_exterior_pair_singular
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (X:Function.Injective ξ)
    (Q:ActualFourFlavorSquare (phaseFugacity θ) ξ η)
    {e f:Fin 3}(E:(univ\{Q.L.x,Q.L.y}:Finset (Fin 3))={e})
    (F:(univ\{Q.L.u,Q.L.v}:Finset (Fin 3))={f})
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=6):
    ¬regularEdge (phaseFugacity θ) (ξ e) (η f):=by
  let Y:=phaseFugacity θ
  have ny:∀a,Y a≠0:=phaseFugacity_nonzero θ
  have U:chiralActiveSet Y ξ η=univ:=eq_of_subset_of_card_le (subset_univ _) (by
    change (chiralActiveSet Y ξ η).card=6 at C
    rw [card_univ,Fintype.card_sum,Fintype.card_fin,C])
  have xe:activeChiralVertex Y ξ η (.inl e):=mem_chiralActiveSet.mp (by rw [U];simp)
  obtain ⟨l,u,pattern⟩:=Q.orient_square_pattern ny nx
  let Y':=orientDoublets Y l u
  have Hny:∀a,Y' a≠0:=orientDoublets_nonzero ny l u
  have M:=orientDoublets_balanced_monomial_only (generic_principal_balanced_monomial_only P A) l u
  have em:e∉({Q.L.x,Q.L.y}:Finset (Fin 3)):=by
    have T:e∈(univ\{Q.L.x,Q.L.y}:Finset (Fin 3)):=by rw [E];simp
    exact (mem_sdiff.mp T).2
  intro Regular
  obtain ⟨⟨j,N⟩,⟨h,D⟩⟩:=active_lower_row_zero_and_pole R ny nt nx nz xe
  have J:j≠f:=fun e=>Regular.1 (e ▸ N)
  have K:h≠f:=fun e=>Regular.2 (e ▸ D)
  have ne:j≠h:=fun e=>principal_zero_pole_separation P (nx _) ⟨N,e.symm ▸ D⟩
  have Pattern:(edgeNum Y' (ξ e) (η Q.L.u)=0∧edgeDen Y' (ξ e) (η Q.L.v)=0)∨
        (edgeNum Y' (ξ e) (η Q.L.v)=0∧edgeDen Y' (ξ e) (η Q.L.u)=0):=by
    simp only [Y',orientDoublets_edgeNum,orientDoublets_edgeDen]
    rcases rank_three_pair_complement_cases F j with rfl|rfl|T
    · rcases rank_three_pair_complement_cases F h with T|rfl|T
      · exact False.elim (ne T.symm)
      · exact Or.inl ⟨N,D⟩
      · exact False.elim (K T)
    · rcases rank_three_pair_complement_cases F h with rfl|T|T
      · exact Or.inr ⟨N,D⟩
      · exact False.elim (ne T.symm)
      · exact False.elim (K T)
    · exact False.elim (J T)
  have Dup:=attached_lower_only_square_duplicate Hny (nz _) (nz _) M pattern Pattern
  apply em
  simpa using Dup.elim (fun h=>Or.inl (X h)) (fun h=>Or.inr (X h))

#print axioms all_active_rank_three_distinct_exterior_pair_singular
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
