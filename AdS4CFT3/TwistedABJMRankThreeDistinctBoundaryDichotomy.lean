import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
/-! # Exact active-label count for Weyl-distinct rank-three finite limits
Every genuine finite nonzero singular rank-three limiting
configuration at generic principal angles has at least four
active gauge labels, from its true simple directed square.
Exactly five active labels require a same-node Weyl collision.
Hence if both limiting node spectra remain distinct, the
active count is four (the isolated chart case) or six (the
remaining non-isolated case). The previously verified regular
ratio dichotomy supplies the full algebraic constraints of
the four-active branch. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem generic_rank_three_distinct_active_count
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (X:Function.Injective ξ)(Z:Function.Injective η)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    (chiralActiveSet (phaseFugacity θ) ξ η).card=4∨
      (chiralActiveSet (phaseFugacity θ) ξ η).card=6:=by
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  have L:=card_le_card Q.vertices_active
  rw [Q.vertices_card] at L
  have U:(chiralActiveSet (phaseFugacity θ) ξ η).card≤6:=by
    simpa using card_le_univ (chiralActiveSet (phaseFugacity θ) ξ η)
  by_contra! H
  have E:(chiralActiveSet (phaseFugacity θ) ξ η).card=5:=by omega
  exact (generic_principal_rank_three_five_active_Weyl_degenerate P A nt Rows nx nz singular E).elim
    (fun h=>h X) (fun h=>h Z)

#print axioms generic_rank_three_distinct_active_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
